import VerifiedTalmud.Catalog
/-! 36a:10. An ox worth two hundred dinars gored one worth two hundred, then another: each of the two injured owners takes a maneh, a hundred dinars. Rabbi Shimon is the Tanna Rabbi Shimon bar Yoḥai. The carcass is worth nothing, so only the goring ox’s two hundred dinars are divided. -/
namespace Talmud.OxWorthTwoHundredGoresAgain
open Catalog

def words : List String := ["רבי", "שמעון", "אומר", "שור", "שוה", "מאתים", "שנגח", "לשור", "שוה", "מאתים", "ואין", "הנבלה", "יפה", "כלום", "זה", "נוטל", "מנה", "וזה", "נוטל", "מנה"]

abbrev share (value parties : Nat) : Nat := value / parties
abbrev proceeds (oxValue carcass : Nat) : Nat := oxValue + carcass

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 6 = ["זה", "נוטל", "מנה", "וזה", "נוטל", "מנה"]) ∧
    (v = 200 → share v 2 = 100) := by
  refine ⟨by decide, ?_⟩
  unfold share
  omega

theorem consequence (c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 4 = ["ואין", "הנבלה", "יפה", "כלום"]) ∧
    (c = 0 → proceeds 200 c = 200) := by
  refine ⟨by decide, ?_⟩
  unfold proceeds
  omega

end Talmud.OxWorthTwoHundredGoresAgain
