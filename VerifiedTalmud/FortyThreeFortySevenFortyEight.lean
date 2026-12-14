import VerifiedTalmud.Catalog
/-! 16b:5–8. The numbers are the basic count, the four presentations added when the blood is mixed for the corners, and the remainder. The count is forty-seven for one who says the blood is mixed for the corners and forty-three for one who says it is not. Rabba and Rava, in the earlier paragraphs of the span, explain how the baraita can arise. The numbers are as before. Counting the pouring of the remainder, which on one view is indispensable, adds one more. -/
namespace Talmud.FortyThreeFortySevenFortyEight
open Catalog

def paragraph5 : List String := ["אמר", "רבה", "משכחת", "לה", "בארבעה", "פרים", "וארבעה", "שעירים"]
def paragraph6 : List String := ["רבא", "אמר", "אפילו", "תימא", "פר", "אחד", "ושעיר", "אחד", "לפגולי", "מרצי"]
def paragraph7 : List String := ["ארבעים", "ושלש", "והתניא", "ארבעים", "ושבע", "לא", "קשיא", "הא", "כמ\"ד", "מערבין", "לקרנות", "והא", "כמ\"ד", "אין", "מערבין"]
def paragraph8 : List String := ["והתניא", "ארבעים", "ושמונה", "לא", "קשיא", "הא", "כמ\"ד", "שירים", "מעכבין", "הא", "כמ\"ד", "שירים", "לא", "מעכבין:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev presentations (base cornersMix remainder : Nat) : Nat := base + cornersMix + remainder

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "משכחת"]) else
  if p = «rava» then decide ((words.drop 8).take 3 = ["רבא", "אמר", "אפילו"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["ארבעים", "ושלש", "והתניא", "ארבעים", "ושבע"]) ∧
    (presentations 43 4 0 = 47 ∧ presentations b 0 0 = b) := by
  refine ⟨by decide, ?_⟩
  unfold presentations
  omega

theorem consequence (b c : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 3 = ["והתניא", "ארבעים", "ושמונה"]) ∧
    (presentations 43 4 1 = 48 ∧ presentations b c 1 = presentations b c 0 + 1) := by
  refine ⟨by decide, ?_⟩
  unfold presentations
  omega

end Talmud.FortyThreeFortySevenFortyEight
