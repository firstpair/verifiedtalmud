import VerifiedTalmud.Catalog
/-! 3:4:11–12. The first flag marks that he said he set aside a quartarius of sanctum in the jug; the second that he is trusted for sanctum. Trust for sanctum carries trust for heave. The first flag marks barrels in which heave is heated, the second wine or oil barrels. Rebbi Yose ben Rebbi Abun (written בירבי בון) explains the mishna’s term. -/
namespace Talmud.QuartariusOfSanctumAndHeaveBarrels
open Catalog

def paragraph11 : List String := ["אִם", "אָמַר", "לוֹ", "הִפְרַשְׁתִּי", "לְתוֹכָהּ", "רְבִיעִית", "בַּקּוֹדֶשׁ", "נֶאֱמָן.", "מֵאַחַר", "שֶׁהוּא", "נֶאֱמָן", "עַל", "הַקּוֹדֶשׁ", "נֶאֱמָן", "עַל", "הַתְּרוּמָה."]
def paragraph12 : List String := ["כַּדֵּי", "יַיִן", "וְכַדֵּי", "שֶׁמֶן", "הַמַּדְמִיעוֹת.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אֵילּוּ", "שֶׁקּוֹדְחִין", "בָּהֶן", "אֶת", "הַדֶּמַע."]

def words : List String := paragraph11 ++ paragraph12
abbrev trustedForHeave (saidQuartarius trustedForSanctum : Bool) := trustedForSanctum || saidQuartarius
abbrev heaveBarrel (heatsHeave wineOrOil : Bool) := heatsHeave && wineOrOil

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 21).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 8).take 8 = ["מֵאַחַר", "שֶׁהוּא", "נֶאֱמָן", "עַל", "הַקּוֹדֶשׁ", "נֶאֱמָן", "עַל", "הַתְּרוּמָה."]) ∧
    (trustedForHeave q true = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (h : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 26).take 5 = ["אֵילּוּ", "שֶׁקּוֹדְחִין", "בָּהֶן", "אֶת", "הַדֶּמַע."]) ∧
    (heaveBarrel h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.QuartariusOfSanctumAndHeaveBarrels
