import VerifiedTalmud.Catalog
/-! 92a:4. The Exilarch in Babylonia and the Nasi in Eretz Yisrael, one each. Rabba is taken as Rabba bar Naḥmani. The flags mark that one prince is in Babylonia and that the hint is read from “you have striven”. A prince outside the land implies an exile. -/
namespace Talmud.TwoPrincesFromJacob
open Catalog

def words : List String := ["כי", "שרית", "[עם", "אלהים", "ועם", "אנשים]", "אמר", "רבה", "רמז", "רמז", "לו", "שעתידים", "שני", "שרים", "לצאת", "ממנו", "ראש", "גולה", "שבבבל", "ונשיא", "שבארץ", "ישראל", "מכאן", "רמז", "לו", "גלות"]

abbrev princes (exilarch nasi : Nat) : Nat := exilarch + nasi
abbrev hintsExile (princeAbroad fromVerse : Bool) : Bool := princeAbroad && fromVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 3 = ["אמר", "רבה", "רמז"]) else
  false

theorem textualCase (e n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 5 = ["לו", "שעתידים", "שני", "שרים", "לצאת"]) ∧
    (e = 1 → n = 1 → princes e n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold princes
  omega

theorem consequence (p v : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 22).take 4 = ["מכאן", "רמז", "לו", "גלות"]) ∧
    (hintsExile p v = true ↔ p = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

end Talmud.TwoPrincesFromJacob
