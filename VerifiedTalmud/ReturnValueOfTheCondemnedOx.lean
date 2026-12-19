import VerifiedTalmud.Catalog
/-! 71b:6. The objection sets ordinary benefit to zero. In Rava’s reconstruction of Rabbi Meir the sentence fell during custody. If intact return discharges the debt and avoided liability counts as value, slaughter destroys that saving. Model Rabbi Ya’akov’s effective return even after sentence and Rabbi Shimon’s recognition of indirect monetary loss separately. Both are needed for this positive valuation. -/
namespace Talmud.ReturnValueOfTheCondemnedOx
open Catalog

def words : List String := ["שור", "הנסקל", "איסורי", "הנאה", "נינהו", "לאו", "דמריה", "קא", "טבח", "(ולאו", "דידיה", "קא", "טבח)"]

def context71bp7 : List String := ["אמר", "רבא", "הכא", "במאי", "עסקינן", "כגון", "שמסרו", "לשומר", "והזיק", "בבית", "שומר", "והועד", "בבית", "שומר", "ונגמר", "דינו", "בבית", "שומר", "ור\"מ", "סבר", "לה", "כרבי", "יעקב", "וס\"ל", "כר'", "שמעון"]
def context71bp8 : List String := ["סבר", "לה", "כרבי", "יעקב", "דאמר", "אף", "משנגמר", "דינו", "החזירו", "שומר", "לבעלים", "מוחזר"]
def context71bp9 : List String := ["וסבר", "לה", "כרבי", "שמעון", "דאמר", "דבר", "הגורם", "לממון", "כממון", "דמי"]
def saved (canReturn indirect : Bool) (debt : Nat) := if canReturn && indirect then debt else 0
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context71bp7.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-meir» then decide ((context71bp7.drop 18).take 5 = ["ור\"מ", "סבר", "לה", "כרבי", "יעקב"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((context71bp8.drop 2).take 10 = ["כרבי", "יעקב", "דאמר", "אף", "משנגמר", "דינו", "החזירו", "שומר", "לבעלים", "מוחזר"]) else
  if p = «shimon-bar-yochai» then decide ((context71bp9.drop 2).take 8 = ["כרבי", "שמעון", "דאמר", "דבר", "הגורם", "לממון", "כממון", "דמי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["שור", "הנסקל", "איסורי", "הנאה", "נינהו"] ∧
     (words.drop 5).take 4 = ["לאו", "דמריה", "קא", "טבח"]) ∧
    (((context71bp7.drop 14).take 4 = ["ונגמר", "דינו", "בבית", "שומר"]) ∧ (0 < n → saved true true n > 0 ∧ saved true true n = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [saved]

theorem consequence (canReturn indirect : Bool) (debt : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 4 = ["לאו", "דמריה", "קא", "טבח"]) ∧
    (((context71bp7.drop 14).take 4 = ["ונגמר", "דינו", "בבית", "שומר"]) ∧ (0 < saved canReturn indirect debt ↔ canReturn = true ∧ indirect = true ∧ 0 < debt)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases canReturn <;> cases indirect <;> simp [saved]

end Talmud.ReturnValueOfTheCondemnedOx
