import VerifiedTalmud.Catalog
/-! 18a:2–3. The Gemara’s count is 277; Rabbi Yehuda HaNasi’s baraita gives 278. The Gemara attributes the two to different tanna’im. Officers of thousands 600, of hundreds 6,000, of fifties 12,000, of tens 60,000. -/
namespace Talmud.JudgesOfIsraelCounted
open Catalog

def paragraph2 : List String := ["והתניא", "רבי", "אומר", "מאתים", "שבעים", "ושמנה", "לא", "קשיא", "הא", "רבי", "יהודה", "הא", "רבנן"]
def paragraph3 : List String := ["תנו", "רבנן", "(שמות", "יח,", "כא)", "ושמת", "עליהם", "שרי", "אלפים", "שרי", "מאות", "שרי", "חמשים", "ושרי", "עשרות", "שרי", "אלפים", "שש", "מאות", "שרי", "מאות", "ששת", "אלפים", "שרי", "חמשים", "שנים", "עשר", "אלף", "שרי", "עשרות", "ששת", "ריבוא", "נמצאו", "דייני", "ישראל", "שבעת", "ריבוא", "ושמונת", "אלפים", "ושש", "מאות:"]

def words : List String := paragraph2 ++ paragraph3
abbrev judges (thousands hundreds fifties tens : Nat) : Nat := thousands + hundreds + fifties + tens

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 3 = ["רבי", "אומר", "מאתים"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 5 = ["רבי", "אומר", "מאתים", "שבעים", "ושמנה"]) ∧
    (a = 277 → b = 278 → b - a = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 45).take 9 = ["נמצאו", "דייני", "ישראל", "שבעת", "ריבוא", "ושמונת", "אלפים", "ושש", "מאות:"]) ∧
    (n = judges 600 6000 12000 60000 → n = 78600) := by
  refine ⟨by decide, ?_⟩
  unfold judges
  omega

end Talmud.JudgesOfIsraelCounted
