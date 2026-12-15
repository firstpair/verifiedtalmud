import VerifiedTalmud.Catalog
/-! 1:5:3. The first flag marks the bones of one’s father or mother, the second that the flesh has rotted away; gathering them is a joy and permitted. Rebbi Meïr, who says this, is left unnamed because his name is followed by a full stop in the text. He mourned on the day of gathering and rejoiced the next day; the first flag marks the day itself, the second the day after. -/
namespace Talmud.GatheringParentsBonesIsJoy
open Catalog

def words : List String := ["וְעוֹד", "אָמַר", "רִבִּי", "מֵאִיר.", "מְלַקֵּט", "אָדָם", "עַצְמוֹת", "אָבִיו", "וְאִמּוֹ", "מִפְּנֵי", "שֶׁשִּׂמְחָה", "הִיא", "לוֹ.", "בָּרִאשׁוֹנָה", "הָיוּ", "קוֹבְרִין", "אוֹתָן", "בְּמַהֲמוֹרוֹת.", "נִתְאַכֵּל", "הַבָּשָׂר", "הָיוּ", "מְלַקְּטִין", "אֶת", "הָ[עֲ]צָמוֹת", "וְקוֹבְרִין", "אוֹתָן", "בַּרָזִים.", "אוֹתוֹ", "הַיּוֹם", "הָיָה", "מִתְאַבֵּל", "וּלְמָחָר", "הָיָה", "שָׂמֵחַ.", "לוֹמַר", "שֶׁנִּינוּחוּ", "אֲבוֹתָיו", "מִן", "הַדִּין."]

abbrev mayGather (parentsBones fleshRotted : Bool) : Bool := parentsBones && fleshRotted
abbrev mourning (dayOfGathering dayAfter : Bool) : Bool := dayOfGathering && !dayAfter

theorem textualCase (r : Bool) :
    ((words.drop 4).take 8 = ["מְלַקֵּט", "אָדָם", "עַצְמוֹת", "אָבִיו", "וְאִמּוֹ", "מִפְּנֵי", "שֶׁשִּׂמְחָה", "הִיא"]) ∧
    (mayGather true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    ((words.drop 27).take 6 = ["אוֹתוֹ", "הַיּוֹם", "הָיָה", "מִתְאַבֵּל", "וּלְמָחָר", "הָיָה"]) ∧
    (mourning true false = true ∧ mourning d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GatheringParentsBonesIsJoy
