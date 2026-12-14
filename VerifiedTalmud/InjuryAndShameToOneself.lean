import VerifiedTalmud.Catalog
/-! 91a:23–24. The flags mark a bodily injury and a matter of shame only. A person may not injure himself. The same flags. Injury to oneself is forbidden; shaming oneself is permitted. -/
namespace Talmud.InjuryAndShameToOneself
open Catalog

def paragraph23 : List String := ["שמרה", "עומדת", "על", "פתח", "חצירה", "וכו':", "והתניא", "אמר", "לו", "ר'", "עקיבא", "צללת", "במים", "אדירים", "והעלית", "חרס", "בידך", "אדם", "רשאי", "לחבל", "בעצמו"]
def paragraph24 : List String := ["אמר", "רבא", "לא", "קשיא", "כאן", "בחבלה", "כאן", "בבושת", "והא", "מתניתין", "בבושת", "הוא"]

def words : List String := paragraph23 ++ paragraph24
abbrev permittedToSelf (bodilyInjury shameOnly : Bool) : Bool := !bodilyInjury && shameOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 4 = ["עקיבא", "צללת", "במים", "אדירים"]) else
  if p = «rava» then decide ((words.drop 21).take 4 = ["אמר", "רבא", "לא", "קשיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["אדם", "רשאי", "לחבל", "בעצמו"]) ∧
    (permittedToSelf true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 4 = ["כאן", "בחבלה", "כאן", "בבושת"]) ∧
    (permittedToSelf false b = b ∧ permittedToSelf true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.InjuryAndShameToOneself
