import VerifiedTalmud.Catalog
/-! 96a:11. Use Rabbi Meir’s table length of twelve handbreadths and the five-handbreadth widths of the two stacks. If Abba Shaul’s bowls share the clear strip side by side, two equal positive integer widths must each be one. This is a fit calculation. The tribal arrangement supplies an adjacent use of the preposition. On the extended reading, beside the stacks also qualifies. No change is needed for literal placement on top. -/
namespace Talmud.SpaceForTheTwoIncenseBowls
open Catalog

def words : List String := ["אבא", "שאול", "אומר", "שם", "היו", "נותנין", "שני", "בזיכי", "לבונה", "של", "לחם", "הפנים", "אמרו", "לו", "והרי", "כבר", "נאמר", "(ויקרא", "כד,", "ז)", "ונתת", "על", "המערכת", "לבונה", "זכה", "אמר", "להם", "הרי", "כבר", "נאמר", "(במדבר", "ב,", "כ)", "ועליו", "מטה", "מנשה"]

def context96ap9 : List String := ["ר'", "מאיר", "אומר", "השלחן", "ארכו", "י\"ב", "ורחבו", "ו'", "לחם", "הפנים", "ארכו", "י'", "ורחבו", "ה'"]
def context96ap11 : List String := ["אבא", "שאול", "אומר", "שם", "היו", "נותנין", "שני", "בזיכי", "לבונה", "של", "לחם", "הפנים", "אמרו", "לו", "והרי", "כבר", "נאמר", "(ויקרא", "כד,", "ז)", "ונתת", "על", "המערכת", "לבונה", "זכה", "אמר", "להם", "הרי", "כבר", "נאמר", "(במדבר", "ב,", "כ)", "ועליו", "מטה", "מנשה"]
def context96ap10 : List String := ["נותן", "ארכו", "כנגד", "רחבו", "של", "שולחן", "כופל", "טפחיים", "מכאן", "וטפחיים", "מכאן", "וטפחיים", "ריוח", "באמצע", "כדי", "שתהא", "הרוח", "מנשבת", "בהם"]
def gap (tableSize width : Nat) := tableSize - (width + width)
def acceptable (beside extended : Bool) := !beside || extended
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context96ap9.drop 0).take 2 = ["ר'", "מאיר"]) else
  if p = «abba-shaul» then decide ((context96ap11.drop 0).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 3).take 9 = ["שם", "היו", "נותנין", "שני", "בזיכי", "לבונה", "של", "לחם", "הפנים"]) ∧
    (((context96ap9.drop 3).take 3 = ["השלחן", "ארכו", "י\"ב"] ∧ (context96ap9.drop 8).take 6 = ["לחם", "הפנים", "ארכו", "י'", "ורחבו", "ה'"] ∧ (context96ap10.drop 11).take 3 = ["וטפחיים", "ריוח", "באמצע"]) ∧ (0 < w → (w + w ≤ gap 12 5 ↔ w = 1))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold gap
  omega

theorem consequence (beside : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 20).take 5 = ["ונתת", "על", "המערכת", "לבונה", "זכה"] ∧
     (words.drop 33).take 3 = ["ועליו", "מטה", "מנשה"]) ∧
    (acceptable beside true ≠ acceptable beside false ↔ beside = true) := by
  refine ⟨by decide, ?_⟩
  cases beside <;> decide

end Talmud.SpaceForTheTwoIncenseBowls
