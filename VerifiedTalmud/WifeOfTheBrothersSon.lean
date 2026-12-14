import VerifiedTalmud.Catalog
/-! 1:1:26. The flags mark a relative listed in the mishna and any other prohibition. His daughter-in-law is listed and forbidden. The wife of his brother’s son is not listed, so absent another prohibition she is permitted. Rebbi Yose is taken, by the project’s convention, as Rebbi Yose bar Zevida; the identification is assumed. -/
namespace Talmud.WifeOfTheBrothersSon
open Catalog

def words : List String := ["וְכַלָּתוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "זֹאת", "אוֹמֶרֶת", "שֶׁמּוּתָּר", "לָאָדָם", "לִישָּׂא", "אֶת", "אֵשֶׁת", "בֶּן", "אָחִיו."]

abbrev forbiddenByList (listed otherProhibition : Bool) : Bool := listed || otherProhibition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 1 = ["וְכַלָּתוֹ."]) ∧
    (forbiddenByList true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 6).take 7 = ["שֶׁמּוּתָּר", "לָאָדָם", "לִישָּׂא", "אֶת", "אֵשֶׁת", "בֶּן", "אָחִיו."]) ∧
    (forbiddenByList false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WifeOfTheBrothersSon
