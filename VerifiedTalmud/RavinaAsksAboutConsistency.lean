import VerifiedTalmud.Catalog
/-! 65a:2. Read the initial speech formula with the prefixed lamed identifying the recipient. Leave Ravina unnumbered. Isolate the interrogative and its entire complement in this paragraph. -/
namespace Talmud.RavinaAsksAboutConsistency
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "לימא", "אזדו", "לטעמייהו"]

abbrev speaker := words[1]?
abbrev addressee := (words.drop 2).take 2
abbrev proposal := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["א\"ל", "רבינא", "לרב", "אשי"]) ∧
    (speaker = some "רבינא" ∧ addressee = ["לרב","אשי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 3 = ["לימא", "אזדו", "לטעמייהו"]) ∧
    (proposal = ["לימא","אזדו","לטעמייהו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinaAsksAboutConsistency
