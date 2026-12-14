import VerifiedTalmud.Catalog
/-! 46b:1–2. The flags mark the head having emerged and a viable child. For a non-viable one the head does not exempt. Only a head with the breath of life counts; for a viable child the emerged head exempts. -/
namespace Talmud.HeadOfAStillbirth
open Catalog

def paragraph1 : List String := ["גמ׳", "אמר", "שמואל", "אין", "הראש", "פוטר", "בנפלים"]
def paragraph2 : List String := ["מ\"ט", "(בראשית", "ז,", "כב)", "כל", "אשר", "נשמת", "רוח", "חיים", "באפיו", "כל", "היכא", "דנשמת", "רוח", "חיים", "באפיו", "הוא", "דחשיב", "רישיה", "אידך", "לא", "חשיב", "רישיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev exemptsFollowing (headOut viable : Bool) := headOut && viable

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["אין", "הראש", "פוטר", "בנפלים"]) ∧
    (exemptsFollowing h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 9 = ["כל", "היכא", "דנשמת", "רוח", "חיים", "באפיו", "הוא", "דחשיב", "רישיה"]) ∧
    (exemptsFollowing true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.HeadOfAStillbirth
