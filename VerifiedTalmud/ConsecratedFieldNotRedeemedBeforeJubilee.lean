import VerifiedTalmud.Catalog
/-! 26a:3–4. The first flag chooses Rabbi Eliezer’s view, the second that the field was redeemed before the Jubilee. For Rabbi Eliezer the priests do not take it. Rabba cites “And if he will not redeem the field … it shall not be redeemed any more.” On the first view an unredeemed field goes to the priests. -/
namespace Talmud.ConsecratedFieldNotRedeemedBeforeJubilee
open Catalog

def paragraph3 : List String := ["רבי", "אליעזר", "אומר", "לא", "נכנסין", "ולא", "נותנין", "[וכו']:"]
def paragraph4 : List String := ["אמר", "רבה", "מ\"ט", "דר\"א", "אמר", "קרא", "(ויקרא", "כז,", "כ)", "ואם", "לא", "יגאל", "את", "השדה", "לא", "יגאל", "עוד", "ואם", "מכר", "את", "השדה", "והיה", "השדה", "בצאתו", "ביובל"]

def words : List String := paragraph3 ++ paragraph4
abbrev toPriests (eliezerView redeemed : Bool) := !eliezerView && !redeemed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 4 = ["רבי", "אליעזר", "אומר", "לא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 3 = ["אמר", "רבה", "מ\"ט"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["רבי", "אליעזר", "אומר", "לא", "נכנסין", "ולא", "נותנין"]) ∧
    (toPriests true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 8 = ["ואם", "לא", "יגאל", "את", "השדה", "לא", "יגאל", "עוד"]) ∧
    (toPriests false false = true ∧ toPriests false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedFieldNotRedeemedBeforeJubilee
