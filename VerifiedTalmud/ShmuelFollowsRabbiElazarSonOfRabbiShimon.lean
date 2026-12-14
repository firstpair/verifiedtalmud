import VerifiedTalmud.Catalog
/-! 75a:11–12. The flags mark one who admitted to a fine before witnesses came and Shmuel’s view. Shmuel, like Rabbi Elazar son of Rabbi Shimon, holds that he still pays. For Shmuel the matter is a dispute of Tannaim; Rav exempts one who admitted first. Without a prior admission all agree that the fine is paid. -/
namespace Talmud.ShmuelFollowsRabbiElazarSonOfRabbiShimon
open Catalog

def paragraph11 : List String := ["אמר", "ליה", "שמואל", "לאו", "איכא", "ר'", "אלעזר", "בר'", "שמעון", "דקאי", "כוותי", "אנא", "דאמרי", "כר'", "אלעזר", "בר'", "שמעון"]
def paragraph12 : List String := ["לשמואל", "ודאי", "תנאי", "היא", "לרב", "מי", "לימא", "תנאי", "היא"]

def words : List String := paragraph11 ++ paragraph12
abbrev paysFine (admittedFirst shmuelView : Bool) := !admittedFirst || shmuelView

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "שמואל"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 5).take 4 = ["ר'", "אלעזר", "בר'", "שמעון"]) else
  if p = «rav» then decide ((words.drop 21).take 2 = ["לרב", "מי"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 6 = ["אנא", "דאמרי", "כר'", "אלעזר", "בר'", "שמעון"]) ∧
    (paysFine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 4 = ["לשמואל", "ודאי", "תנאי", "היא"]) ∧
    (paysFine true false = false ∧ paysFine false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShmuelFollowsRabbiElazarSonOfRabbiShimon
