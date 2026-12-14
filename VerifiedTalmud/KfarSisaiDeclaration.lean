import VerifiedTalmud.Catalog
/-! 6b:1–2. Rabbi Yishmael told the agent from Kfar Sisai, outside the Land, that he must say it so that witnesses would not be needed. The flag marks an agent from abroad. If the husband comes to contest the bill of divorce, we pay him no attention. The flag marks a declared bill. -/
namespace Talmud.KfarSisaiDeclaration
open Catalog

def paragraph1 : List String := ["ואי", "עבדת", "אהנית", "מאי", "אי", "עבדת", "אהנית", "דאי", "אתי", "בעל", "מערער", "לא", "משגחינן", "ביה"]
def paragraph2 : List String := ["כדתניא", "מעשה", "באדם", "אחד", "שהביא", "גט", "לפני", "רבי", "ישמעאל", "אמר", "לו", "צריך", "אני", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "או", "איני", "צריך", "אמר", "לו", "בני", "מהיכן", "אתה", "אמר", "לו", "רבי", "מכפר", "סיסאי", "אני", "אמר", "לו", "צריך", "אתה", "לומר.", "בפני", "נכתב", "ובפני", "נחתם", "שלא", "תיזקק", "לעדים"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustDeclare (fromAbroad : Bool) : Bool := fromAbroad
abbrev contestHeeded (declared : Bool) : Bool := !declared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 3 = ["לפני", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 46).take 4 = ["אמר", "לו", "צריך", "אתה"]) ∧
    (mustDeclare true = true ∧ mustDeclare false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 7 = ["דאי", "אתי", "בעל", "מערער", "לא", "משגחינן", "ביה"]) ∧
    (contestHeeded true = false ∧ contestHeeded false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KfarSisaiDeclaration
