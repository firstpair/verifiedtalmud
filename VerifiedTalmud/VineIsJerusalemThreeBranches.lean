import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 92a:9. The three branches are the Sanctuary, the king and the High Priest. He reads the whole verse in one place. The first flag marks the vine as Jerusalem, the second the branches as parts of it. -/
namespace Talmud.VineIsJerusalemThreeBranches
open Catalog

def words : List String := ["אמר", "ר\"ג", "עדיין", "צריכין", "אנו", "למודעי", "דמוקים", "ליה", "כוליה", "בחד", "מקום", "רבי", "אלעזר", "המודעי", "אומר", "גפן", "זה", "ירושלים", "שלשה", "שריגים", "זה", "מקדש", "מלך", "וכהן", "גדול", "והיא", "כפורחת", "עלתה", "נצה", "אלו", "פרחי", "כהונה", "הבשילו", "אשכלותיה", "ענבים", "אלו", "נסכים"]

abbrev branches (sanctuary king highPriest : Nat) : Nat := sanctuary + king + highPriest
abbrev oneLocation (vineJerusalem branchesInIt : Bool) := vineJerusalem && branchesInIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hamodai» then decide ((words.drop 11).take 4 = ["רבי", "אלעזר", "המודעי", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 1 = ["ר\"ג"]) else
  false

theorem textualCase (a b c : Nat) :
    (participant «rabban-gamliel» = true) ∧
    ((inPassage «rabbi-elazar-hamodai» = true ∧
     (words.drop 18).take 7 = ["שלשה", "שריגים", "זה", "מקדש", "מלך", "וכהן", "גדול"]) ∧
    (a = 1 → b = 1 → c = 1 → branches a b c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold branches
  omega

theorem consequence (b v : Bool) :
    (participant «rabban-gamliel» = true) ∧
    ((inPassage «rabbi-elazar-hamodai» = true ∧
     (words.drop 6).take 5 = ["דמוקים", "ליה", "כוליה", "בחד", "מקום"]) ∧
    (oneLocation true true = true ∧ oneLocation false b = false ∧ oneLocation v false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> decide

end Talmud.VineIsJerusalemThreeBranches
