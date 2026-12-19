import VerifiedTalmud.Catalog
/-! 22b:1–2. Ascents and descents. I saw your head among the pillars. -/
namespace Talmud.ISawYourHeadAmongThePillars
open Catalog

def paragraph1 : List String := ["אילימא", "משום", "דמקיף", "לה", "סולמא", "דצור", "מהך", "גיסא", "ומחתנא", "דגדר", "מהך", "גיסא", "בבל", "נמי", "מקיף", "לה", "פרת", "מהך", "גיסא", "ודיגלת", "מהאי", "גיסא", "דכולא", "עלמא", "נמי", "מקיף", "אוקיינוס", "דילמא", "מעלות", "ומורדות", "קאמרת"]
def paragraph2 : List String := ["א\"ל", "קרקפנא", "חזיתיה", "לרישך", "בי", "עמודי", "כי", "א\"ר", "יוחנן", "להא", "שמעתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev present3987 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 3 = ["כי", "א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 4 = ["דילמא", "מעלות", "ומורדות", "קאמרת"]) ∧
    (present3987 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 5 = ["קרקפנא", "חזיתיה", "לרישך", "בי", "עמודי"]) ∧
    (present3987 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ISawYourHeadAmongThePillars
