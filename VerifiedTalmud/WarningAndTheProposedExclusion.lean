import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:5. Read the introductory clause as a suggestion under examination. Rav Hamnuna’s statement conflicts with the proposed exclusion. It admits a warning and states the consequence for teruma. -/
namespace Talmud.WarningAndTheProposedExclusion
open Catalog

def words : List String := ["ואלא", "למעוטי", "עובד", "כוכבים", "והאמר", "רב", "המנונא", "עובד", "כוכבים", "מקנין", "על", "ידו", "ופוסל", "בתרומה"]

abbrev exclusion := words.take 4
abbrev reported := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 5).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואלא", "למעוטי", "עובד", "כוכבים"]) ∧
    (exclusion = ["ואלא","למעוטי","עובד","כוכבים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 4).take 10 = ["והאמר", "רב", "המנונא", "עובד", "כוכבים", "מקנין", "על", "ידו", "ופוסל", "בתרומה"]) ∧
    (reported = ["עובד","כוכבים","מקנין","על","ידו","ופוסל","בתרומה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarningAndTheProposedExclusion
