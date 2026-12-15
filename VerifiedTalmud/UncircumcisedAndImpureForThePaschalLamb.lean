import VerifiedTalmud.Catalog
/-! 69a:14–15. An uncircumcised man who did not circumcise himself is liable to karet, according to Rabbi Eliezer, though he is not fit at the moment. The first flag is that he is fit now; the second that he can remove the obstacle himself, as the uncircumcised man can by circumcising. Rabbi Eliezer is taken to be the Tanna Rabbi Eliezer ben Hyrcanus. Rabba answers that Rabbi Eliezer holds that the lamb is not slaughtered nor its blood sprinkled for one impure from a creeping animal: his purity waits for nightfall and is not in his hands alone, so he is not counted fit. The model assumes this is the distinction between the two cases. -/
namespace Talmud.UncircumcisedAndImpureForThePaschalLamb
open Catalog

def paragraph14 : List String := ["איתיביה", "אביי", "ערל", "שלא", "מל", "ענוש", "כרת", "דברי", "רבי", "אליעזר", "והא", "הכא", "דגברא", "גופיה", "לא", "חזי", "וקתני", "ענוש", "כרת", "אלמא", "רמי", "חיובא", "עליה"]
def paragraph15 : List String := ["אמר", "רבה", "קסבר", "רבי", "אליעזר", "אין", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]

def words : List String := paragraph14 ++ paragraph15
abbrev obligationFalls (fitNow canFixHimself : Bool) := fitNow || canFixHimself

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["איתיביה", "אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 23).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 5 = ["ערל", "שלא", "מל", "ענוש", "כרת"]) ∧
    (obligationFalls false true = true ∧ obligationFalls true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 9 = ["קסבר", "רבי", "אליעזר", "אין", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]) ∧
    (obligationFalls f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.UncircumcisedAndImpureForThePaschalLamb
