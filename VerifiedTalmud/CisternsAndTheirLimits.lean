import VerifiedTalmud.Catalog
/-! 45b:10–13. The second flag is the view that ownerless objects acquire their own place of rest. Two thousand cubits on each of two opposite sides. Abaye assigns the baraita to Rabbi Yoḥanan ben Nuri and the Mishnah to the Rabbis. -/
namespace Talmud.CisternsAndTheirLimits
open Catalog

def paragraph10 : List String := ["יתיב", "אביי", "וקאמר", "לה", "להא", "שמעתא", "א\"ל", "רב", "ספרא", "לאביי", "ודילמא", "בגשמים", "הסמוכין", "לעיר", "עסקינן", "ואנשי", "אותה", "העיר", "דעתם", "עילייהו"]
def paragraph11 : List String := ["אמר", "ליה", "לא", "ס\"ד", "דתנן", "בור", "של", "יחיד", "כרגלי", "יחיד", "ושל", "אותה", "העיר", "כרגלי", "אותה", "העיר", "ושל", "עולי", "בבל", "כרגלי", "הממלא"]
def paragraph12 : List String := ["ותניא", "בור", "של", "שבטים", "יש", "להן", "אלפים", "אמה", "לכל", "רוח", "קשיין", "אהדדי"]
def paragraph13 : List String := ["אלא", "לאו", "ש\"מ", "הא", "רבי", "יוחנן", "בן", "נורי", "הא", "רבנן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev likeDrawer (ownerless acquiresResidence : Bool) := ownerless && !acquiresResidence
abbrev reach (perSide sides : Nat) : Nat := perSide * sides

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["יתיב", "אביי"]) else
  if p = «rav-safra» then decide ((words.drop 7).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 57).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 36).take 5 = ["ושל", "עולי", "בבל", "כרגלי", "הממלא"]) ∧
    (likeDrawer true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 45).take 6 = ["יש", "להן", "אלפים", "אמה", "לכל", "רוח"]) ∧
    (reach 2000 2 = 4000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CisternsAndTheirLimits
