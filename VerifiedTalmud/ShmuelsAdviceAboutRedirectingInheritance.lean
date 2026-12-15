import VerifiedTalmud.Catalog
/-! 133b:11. Model Shmuel’s advice to Rav Yehuda about attendance only. The Boolean tracks diversion away from the heir. Both examples fall within the warning. This does not judge the validity of a completed transfer. -/
namespace Talmud.ShmuelsAdviceAboutRedirectingInheritance
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "ת\"ש", "דאמר", "ליה", "שמואל", "לרב", "יהודה", "שיננא", "לא", "תיהוי", "בי", "עבורי", "אחסנתא", "ואפילו", "מברא", "בישא", "לברא", "טבא", "וכ\"ש", "מברא", "לברתא"]

inductive Transfer where | betterSon | daughter deriving DecidableEq
abbrev attend (redirect : Bool) (_recipient : Transfer) := !redirect

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 10 = ["לא", "תיהוי", "בי", "עבורי", "אחסנתא", "ואפילו", "מברא", "בישא", "לברא", "טבא"]) ∧
    (attend true .betterSon = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Transfer) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 3 = ["וכ\"ש", "מברא", "לברתא"]) ∧
    (attend true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShmuelsAdviceAboutRedirectingInheritance
