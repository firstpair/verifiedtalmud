import VerifiedTalmud.Catalog
/-! 92b:10–11. It refers only to one who deliberately skipped the first Pesaḥ; the plural only mirrors “exempt” in the first clause. The second flag marks an excuse such as impurity. Plain Rav Naḥman is Rav Naḥman bar Yaakov. Rabbi Akiva’s: the verse states both impurity and a distant journey as grounds for the second Pesaḥ; either suffices. -/
namespace Talmud.IntentionalOnlyLiableKaret
open Catalog

def paragraph10 : List String := ["ורב", "נחמן", "אמר", "לך", "לעולם", "אמזיד", "לחודיה", "ובדין", "הוא", "דאיבעי", "ליה", "למיתנא", "חייב", "והאי", "דקתני", "חייבין", "איידי", "דתנא", "רישא", "פטורין", "תנא", "סיפא", "חייבין"]
def paragraph11 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתניא", "ר\"ע", "אומר", "נאמר", "(במדבר", "ט,", "י)", "טמא", "ונאמ'", "(במדבר", "ט,", "י)", "בדרך", "רחוקה"]

def words : List String := paragraph10 ++ paragraph11
abbrev karet (deliberate excused : Bool) : Bool := deliberate && !excused
abbrev secondPesach (impure distant : Bool) : Bool := impure || distant

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 24).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-akiva» then decide ((words.drop 30).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 3 = ["לעולם", "אמזיד", "לחודיה"]) ∧
    (karet true false = true ∧ karet d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 41).take 2 = ["בדרך", "רחוקה"]) ∧
    (secondPesach false t = t ∧ secondPesach true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IntentionalOnlyLiableKaret
