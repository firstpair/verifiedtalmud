import VerifiedTalmud.Catalog
/-! 110a:19. The repeated term links the portions. Each ordered pair records what fails to nullify what. In the premise one handful does not nullify another. The remainder replaces the first handful. The second position remains a handful throughout. -/
namespace Talmud.ZeirasTwoUsesOfBurning
open Catalog

def words : List String := ["אמר", "רבי", "זירא", "נאמרה", "הקטרה", "בקומץ", "ונאמרה", "הקטרה", "בשירים", "מה", "הקטרת", "קומץ", "אין", "קומץ", "מבטל", "חבירו", "אף", "הקטרת", "שירים", "אין", "שירים", "מבטלין", "קומץ:"]

inductive Portion where | handful | remainder deriving DecidableEq
abbrev doesNotCancel := [(Portion.handful,Portion.handful),(.remainder,.handful)]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 6 = ["נאמרה", "הקטרה", "בקומץ", "ונאמרה", "הקטרה", "בשירים"] ∧
     (words.drop 12).take 4 = ["אין", "קומץ", "מבטל", "חבירו"]) ∧
    (words.count "הקטרה" = 2 ∧ doesNotCancel.head? = some (.handful,.handful)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 16).take 7 = ["אף", "הקטרת", "שירים", "אין", "שירים", "מבטלין", "קומץ:"]) ∧
    (doesNotCancel.map Prod.fst = [.handful,.remainder] ∧ doesNotCancel.map Prod.snd = [.handful,.handful]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeirasTwoUsesOfBurning
