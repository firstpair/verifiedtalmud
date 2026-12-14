import VerifiedTalmud.Catalog
/-! 53a:1–3. Four: stoning, burning, the sword and strangulation, one each. They differ as Rabbi Shimon and the Rabbis do on the order of severity; leaving strangulation out of four leaves three modes. -/
namespace Talmud.FourDeathsLearnedByTradition
open Catalog

def paragraph1 : List String := ["בשלמא", "לר'", "יונתן", "כדקא", "מפרש", "רבי", "טעמא", "אלא", "לרבי", "יאשיה", "ממאי", "דאיכא", "חנק", "בעולם", "אימא", "סייף"]
def paragraph2 : List String := ["אמר", "רבא", "ארבע", "מיתות", "גמרא", "גמירי", "להו"]
def paragraph3 : List String := ["מאי", "לא", "מפני", "שהיא", "קלה", "קמיפלגי", "בפלוגתא", "דרבי", "שמעון", "ורבנן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev deathTypes (stoning burning sword strangling : Nat) := stoning + burning + sword + strangling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 1).take 3 = ["לר'", "יונתן", "כדקא"]) else
  if p = «rabi» then decide ((words.drop 4).take 3 = ["מפרש", "רבי", "טעמא"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 8).take 2 = ["לרבי", "יאשיה"]) else
  if p = «rava» then decide ((words.drop 16).take 3 = ["אמר", "רבא", "ארבע"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 30).take 3 = ["דרבי", "שמעון", "ורבנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 5 = ["ארבע", "מיתות", "גמרא", "גמירי", "להו"]) ∧
    (deathTypes 1 1 1 1 = n → n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold deathTypes
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 4 = ["בפלוגתא", "דרבי", "שמעון", "ורבנן"]) ∧
    (deathTypes 1 1 1 0 = n → n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold deathTypes
  omega

end Talmud.FourDeathsLearnedByTradition
