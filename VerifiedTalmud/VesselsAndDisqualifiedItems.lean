import VerifiedTalmud.Catalog
/-! 87a:12–13. Whether service vessels sanctify disqualified items. He answered from the mishna: vessels sanctify what is fit for them, like the altar and ramp. The first flag is that the item is fit for the vessel; the second that it is disqualified. He asked whether such an item may be offered at the outset. The first flag is that the vessel sanctified it; the second that it is offered at the outset. -/
namespace Talmud.VesselsAndDisqualifiedItems
open Catalog

def paragraph12 : List String := ["בעא", "מיניה", "ר\"ל", "מר\"י", "כלי", "שרת", "מהו", "שיקדשו", "את", "הפסולין", "א\"ל", "תניתוה", "כשם", "שהמזבח", "והכבש", "מקדשין", "את", "הראוי", "להן", "כך", "כלים", "מקדשין"]
def paragraph13 : List String := ["א\"ל", "לכתחילה", "ליקרב", "קמיבעי", "לי", "הא", "נמי", "תנינא"]

def words : List String := paragraph12 ++ paragraph13
abbrev sanctifies (fitForIt disqualified : Bool) : Bool := fitForIt || !disqualified
abbrev offered (sanctified initially : Bool) : Bool := sanctified && initially

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["מר\"י"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["כלי", "שרת", "מהו", "שיקדשו", "את", "הפסולין"]) ∧
    (sanctifies true d = true ∧ sanctifies false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["לכתחילה", "ליקרב", "קמיבעי", "לי"]) ∧
    (offered true true = true ∧ offered false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.VesselsAndDisqualifiedItems
