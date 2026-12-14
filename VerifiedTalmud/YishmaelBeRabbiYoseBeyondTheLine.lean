import VerifiedTalmud.Catalog
/-! 30b:9–10. He declared it ownerless to everyone (first flag); that he then held the man back by a mere word (second flag) does not affect the renunciation. An undignified elder is exempt; he acted beyond the letter of the law, which the second flag marks. -/
namespace Talmud.YishmaelBeRabbiYoseBeyondTheLine
open Catalog

def paragraph9 : List String := ["אלא", "רבי", "ישמעאל", "ברבי", "יוסי", "לכולי", "עלמא", "אפקרינהו", "ובמלתא", "בעלמא", "הוא", "דאוקמיה"]
def paragraph10 : List String := ["והא", "רבי", "ישמעאל", "ברבי", "יוסי", "זקן", "ואינו", "לפי", "כבודו", "הוה", "ר'", "ישמעאל", "ברבי", "יוסי", "לפנים", "משורת", "הדין", "הוא", "דעבד"]

def words : List String := paragraph9 ++ paragraph10
abbrev validRenounce (toEveryone byWordOnly : Bool) := toEveryone
abbrev mustLoad (elderUndignified beyondLine : Bool) := !elderUndignified || beyondLine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 1).take 5 = ["רבי", "ישמעאל", "ברבי", "יוסי", "לכולי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 5).take 3 = ["לכולי", "עלמא", "אפקרינהו"]) ∧
    (validRenounce true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 26).take 5 = ["לפנים", "משורת", "הדין", "הוא", "דעבד"]) ∧
    (mustLoad true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YishmaelBeRabbiYoseBeyondTheLine
