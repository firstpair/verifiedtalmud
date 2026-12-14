import VerifiedTalmud.Catalog
/-! 61b:2–3. Two daughters from each of two wives. Each daughter is encoded by whether she belongs to the older group and whether she is the older of her pair. On the view attributed to Rabbi Meir (abbreviated ר"מ in the Hebrew and not modeled as a person) only the younger daughter of the younger group is free. Rabbi Yose forbids only the older daughter of the older group, the narrowest reading of “my older daughter”. -/
namespace Talmud.OlderDaughterOfWhichGroup
open Catalog

def paragraph2 : List String := ["ורמינהי", "מי", "שיש", "לו", "שתי", "כיתי", "בנות", "משתי", "נשים", "ואמר", "קדשתי", "את", "בתי", "הגדולה", "ואיני", "יודע", "אם", "גדולה", "שבגדולות", "אם", "גדולה", "שבקטנות", "ואם", "קטנה", "שבגדולות", "שהיא", "גדולה", "מן", "הגדולה", "שבקטנות", "כולן", "אסורות", "דברי", "ר\"מ", "חוץ", "מן", "הקטנה", "שבקטנות"]
def paragraph3 : List String := ["רבי", "יוסי", "אומר", "כולן", "מותרות", "חוץ", "מן", "הגדולה", "שבגדולות"]

def words : List String := paragraph2 ++ paragraph3
abbrev forbiddenMeir (fromOlderGroup isOlder : Bool) := fromOlderGroup || isOlder
abbrev forbiddenYose (fromOlderGroup isOlder : Bool) := fromOlderGroup && isOlder
abbrev daughters : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 38).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 2 = ["כולן", "אסורות"]) ∧
    ((daughters.filter (fun d => forbiddenMeir d.1 d.2)).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 41).take 6 = ["כולן", "מותרות", "חוץ", "מן", "הגדולה", "שבגדולות"]) ∧
    ((daughters.filter (fun d => forbiddenYose d.1 d.2)).length = 1 ∧ forbiddenYose true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OlderDaughterOfWhichGroup
