import VerifiedTalmud.Catalog
/-! 4a:32–33. Take the two counts of liabilities for eating fat of consecrated animals. Count ox, sheep and goat once each, matching the three sets of lashes ascribed to Rabbi Yishmael. -/
namespace Talmud.LashesForConsecratedFat
open Catalog

def paragraph32 : List String := ["אלא", "אמר", "רב", "ששת", "כגון", "דאכל", "חלב", "דהקדש", "ור'", "יהודה", "היא", "דתניא", "אכל", "חלב", "נבלה", "אכל", "חלב", "מוקדשין", "חייב", "שתים", "ר'", "יהודה", "אומר", "חלב", "מוקדשין", "לוקה", "שלש"]
def paragraph33 : List String := ["מחייכו", "עלה", "במערבא", "ונוקמה", "כגון", "חלב", "דשור", "וכשב", "ועז", "ור'", "ישמעאל", "היא", "דאמר", "לוקה", "שלש"]

def words : List String := paragraph32 ++ paragraph33


def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 1 = ["ששת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["יהודה", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 37).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 5 = ["אכל", "חלב", "מוקדשין", "חייב", "שתים"] ∧
     (words.drop 23).take 4 = ["חלב", "מוקדשין", "לוקה", "שלש"]) ∧
    (a = 2 → b = 3 → b = a + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x y z : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 5 = ["כגון", "חלב", "דשור", "וכשב", "ועז"]) ∧
    (x = 1 → y = 1 → z = 1 → x + y + z = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LashesForConsecratedFat
