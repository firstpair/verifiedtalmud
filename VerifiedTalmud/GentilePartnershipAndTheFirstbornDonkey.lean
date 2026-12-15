import VerifiedTalmud.Catalog
/-! 2a:3–4. Rabbi Yehuda says a partnership with a gentile is obligated; the mishna teaches it is exempt. The flags select Rabbi Yehuda’s view and mark the partnership. Rabbi Yehuda’s; anyone the model marks as obligating the partnership is he. -/
namespace Talmud.GentilePartnershipAndTheFirstbornDonkey
open Catalog

def paragraph3 : List String := ["צריכי", "דאי", "תנא", "לוקח", "ה\"א", "משום", "דקא", "מייתי", "לה", "לקדושה", "אבל", "מוכר", "דקא", "מפקע", "לה", "מקדושה", "אימא", "ליקנסיה", "קמ\"ל"]
def paragraph4 : List String := ["והמשתתף", "לו", "למה", "לי", "לאפוקי", "מדרבי", "יהודה", "דאמר", "שותפות", "עובד", "כוכבים", "חייבת", "בבכורה", "קמשמע", "לן", "דפטורה", "מן", "הבכורה"]

def words : List String := paragraph3 ++ paragraph4
abbrev obligated (yehudaView partnership : Bool) : Bool := yehudaView && partnership
abbrev obligates (p : Person) : Bool := decide (p = «rabbi-yehudah-b-ilai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 2 = ["מדרבי", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 6 = ["דאמר", "שותפות", "עובד", "כוכבים", "חייבת", "בבכורה"]) ∧
    (obligated true true = true ∧ obligated false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 3 = ["לאפוקי", "מדרבי", "יהודה"]) ∧
    (∀ p : Person, obligates p = true → p = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.GentilePartnershipAndTheFirstbornDonkey
