import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83a:5–6. The flags mark a bone of an offering and its having served as a base for leftover meat or marrow. Rabbi Yitzḥak, his source, is not linked because the name has several bearers. A bone with no marrow could simply be discarded, so the Mishnah must mean bones holding marrow that became leftover. -/
namespace Talmud.BonesServingLeftover
open Catalog

def paragraph5 : List String := ["גמ׳", "אמר", "רב", "מרי", "בר", "אבוה", "א\"ר", "יצחק", "עצמות", "קדשים", "ששימשו", "נותר", "מטמאין", "את", "הידים", "הואיל", "ונעשה", "בסיס", "לדבר", "האסור", "נימא", "מסייע", "לי'", "העצמות", "והגידים", "והנותר", "ישרפו", "לט\"ז"]
def paragraph6 : List String := ["הני", "עצמות", "ה\"ד", "אילימא", "דלית", "בהו", "מוח", "למה", "בשריפה", "נשדינהו", "אלא", "פשיטא", "דאית", "בהו", "מוח"]

def words : List String := paragraph5 ++ paragraph6
abbrev defilesHands (offeringBone basisForLeftover : Bool) := offeringBone && basisForLeftover
abbrev mustBurn (hasMarrow leftover : Bool) := hasMarrow && leftover

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-avuh» then decide ((words.drop 3).take 3 = ["מרי", "בר", "אבוה"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rav-mari-b-avuh» = true ∧
     (words.drop 8).take 7 = ["עצמות", "קדשים", "ששימשו", "נותר", "מטמאין", "את", "הידים"]) ∧
    (defilesHands b s = true ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-mari-b-avuh» = true ∧
     (words.drop 38).take 5 = ["אלא", "פשיטא", "דאית", "בהו", "מוח"]) ∧
    (mustBurn m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BonesServingLeftover
