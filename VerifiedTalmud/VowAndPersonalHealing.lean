import VerifiedTalmud.Catalog
/-! 13:2:4. One speaks of a vow forbidding his body, the other his property; personal healing is allowed when the vow concerns property. The pair is written רבי יהודה ורבי יוסי while the English has Rebbi Judan; neither is linked. Even if another healer exists he may heal personally, for not by everyone is a person healed. -/
namespace Talmud.VowAndPersonalHealing
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "מְרַפְּאֵהוּ", "רִיפּוּי", "נֶפֶשׁ", "אֲבָל", "לֹא", "רִיפּוּי", "מָמוֹן.", "רִבִּי", "יְהוּדָה", "וְרִבִּי", "יוֹסֵי.", "חַד", "אָמַר.", "כָּאן", "בִּמְדִירָה", "מִגּוּפוֹ", "כָּאן", "בִּמְדִירָה", "מִנְכָסָיו.", "וְחָרָנָה", "אָמַר.", "כָּאן", "בְּשֶׁיֵּשׁ", "לוֹ", "מִי", "יְרַפְּאֶנּוּ", "וְכָאן", "בְּשֶׁאֵין", "לוֹ", "מִי", "יְרַפְּאֶנּוּ.", "אִם", "מִי", "שֶׁיֵּשׁ", "לוֹ", "מִי", "יְרַפְּאֶנּוּ", "אֲפִילוּ", "רְפוּאַת", "נֶפֶשׁ", "לֹא", "יְרַפְּאֶנּוּ.", "שֶׁלֹּא", "מִן", "הַכֹּל", "אָדָם", "זוֹכֶה", "לְהִתְרַפּאוֹת."]

abbrev healsFirstView (vowOnProperty personal : Bool) := vowOnProperty && personal
abbrev healsFinal (personal otherHealer : Bool) := personal

theorem textualCase (v : Bool) :
    ((words.drop 15).take 6 = ["כָּאן", "בִּמְדִירָה", "מִגּוּפוֹ", "כָּאן", "בִּמְדִירָה", "מִנְכָסָיו."]) ∧
    (healsFirstView v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (o : Bool) :
    ((words.drop 44).take 6 = ["שֶׁלֹּא", "מִן", "הַכֹּל", "אָדָם", "זוֹכֶה", "לְהִתְרַפּאוֹת."]) ∧
    (healsFinal true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.VowAndPersonalHealing
