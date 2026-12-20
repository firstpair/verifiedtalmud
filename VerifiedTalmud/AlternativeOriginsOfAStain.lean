import VerifiedTalmud.Catalog
/-! 58b:4. Take handling, proximity and a plausible insect source as independent possible explanations. The subsequent wound question in Rabbi Akiva’s case illustrates the need for a source capable of accounting for the stain. Hold the stated size test fixed for the comparison. Relaxing the requirement of a witnessed killing matters only within the size limit. -/
namespace Talmud.AlternativeOriginsOfAStain
open Catalog

def words : List String := ["מתני׳", "ותולה", "בכל", "דבר", "שהיא", "יכולה", "לתלות", "שחטה", "בהמה", "חיה", "ועוף", "נתעסקה", "בכתמים", "או", "שישבה", "בצד", "העסוקין", "בהן", "הרגה", "מאכולת", "הרי", "זו", "תולה", "בה"]
def context58bp5 : List String := ["עד", "כמה", "תולה", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "עד", "כגריס", "של", "פול", "ואף", "ע\"פ", "שלא", "הרגה", "ותולה", "בבנה", "או", "בבעלה", "אם", "יש", "בה", "מכה", "והיא", "יכולה", "להגלע", "ולהוציא", "דם", "הרי", "זו", "תולה"]
def context58bp6 : List String := ["מעשה", "באשה", "אחת", "שבאת", "לפני", "ר\"ע", "אמרה", "לו", "ראיתי", "כתם", "אמר", "לה", "שמא", "מכה", "היתה", "ביך", "אמרה", "לו", "הן", "וחיתה", "אמר", "לה", "שמא", "יכולה", "להגלע", "ולהוציא", "דם", "אמרה", "לו", "הן", "וטהרה", "ר\"ע"]


def explains (handled nearby insect : Bool) := handled || nearby || insect
def insectCase (withinSize witnessed lenient : Bool) := withinSize && (witnessed || lenient)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((context58bp5.drop 3).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  if p = «rabbi-akiva» then decide ((context58bp6.drop 5).take 1 = ["ר\"ע"]) else
  false

theorem alternatives (h i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context58bp6.drop 22).take 5 = ["שמא", "יכולה", "להגלע", "ולהוציא", "דם"] ∧
     (words.drop 1).take 6 = ["ותולה", "בכל", "דבר", "שהיא", "יכולה", "לתלות"] ∧
     (words.drop 11).take 7 = ["נתעסקה", "בכתמים", "או", "שישבה", "בצד", "העסוקין", "בהן"]) ∧
    (explains h true i ≠ explains h false i ↔ h = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem insect (b w : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (context58bp5.drop 8).take 4 = ["עד", "כגריס", "של", "פול"] ∧
     (words.drop 18).take 6 = ["הרגה", "מאכולת", "הרי", "זו", "תולה", "בה"]) ∧
    (insectCase b w false ≠ insectCase b w true ↔ b = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.AlternativeOriginsOfAStain
