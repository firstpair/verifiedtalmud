import VerifiedTalmud.Catalog
/-! 96a:14. Apply the general orientation to Rabbi Yehuda’s table. Each loaf occupies five along the long axis. Check the required span directly since truncated subtraction alone cannot distinguish a shortfall from exact fit. Lay the length of each loaf across the width of the table. Deduct two widths of five from its projection along the Temple. Compare the twelve by six table with the ten by five table. -/
namespace Talmud.AxialOrientationOfTheTable
open Catalog

def words : List String := ["כל", "הכלים", "שהיו", "במקדש", "ארכן", "לארכו", "של", "בית:"]
def context96ap8 : List String := ["נותן", "ארכו", "כנגד", "רחבו", "של", "שולחן", "וכופל", "טפחיים", "ומחצה", "מכאן", "וטפחיים", "ומחצה", "מכאן", "נמצא", "ארכו", "ממלא", "רחבו", "של", "שולחן", "דברי", "רבי", "יהודה"]
def context96ap9 : List String := ["ר'", "מאיר", "אומר", "השלחן", "ארכו", "י\"ב", "ורחבו", "ו'", "לחם", "הפנים", "ארכו", "י'", "ורחבו", "ה'"]
def context96ap7 : List String := ["השולחן", "ארכו", "עשרה", "ורחבו", "חמשה", "לחם", "הפנים", "ארכו", "עשרה", "ורחבו", "חמשה"]
def context96ap10 : List String := ["נותן", "ארכו", "כנגד", "רחבו", "של", "שולחן", "כופל", "טפחיים", "מכאן", "וטפחיים", "מכאן", "וטפחיים", "ריוח", "באמצע", "כדי", "שתהא", "הרוח", "מנשבת", "בהם"]


def roomAlongTemple (tableLength tableWidth : Nat) (along : Bool) :=
  (if along then tableLength else tableWidth) - 2 * 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context96ap8.drop 19).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((context96ap9.drop 0).take 3 = ["ר'", "מאיר", "אומר"]) else
  false

theorem exactFit (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context96ap7.drop 0).take 5 = ["השולחן", "ארכו", "עשרה", "ורחבו", "חמשה"] ∧
     (words.drop 0).take 8 = ["כל", "הכלים", "שהיו", "במקדש", "ארכן", "לארכו", "של", "בית:"]) ∧
    (10 ≤ (if a then 10 else 5 : Nat) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem gap (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context96ap10.drop 0).take 6 = ["נותן", "ארכו", "כנגד", "רחבו", "של", "שולחן"] ∧
     (words.drop 4).take 4 = ["ארכן", "לארכו", "של", "בית:"]) ∧
    ((roomAlongTemple 12 6 a = 2 ↔ a = true) ∧ roomAlongTemple 10 5 a = 0) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AxialOrientationOfTheTable
