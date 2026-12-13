import VerifiedTalmud.Catalog
/-! 72b:2. The named chain from Rabbi Akiva to Rav Ashi has one two-step link between Rabbi and Rava. It passes through Rav Yehuda. This checks the sequence as told, without supplying external dates. Taking the passage’s succession principle as a premise, each successor is already born by the death of the predecessor, in keeping with the illustration about Eli and Samuel. The inequalities do not require equality of dates. -/
namespace Talmud.TheSuccessionFromAkivaToAshi
open Catalog

def words : List String := ["דאמר", "מר", "כשמת", "ר'", "עקיבא", "נולד", "רבי", "כשמת", "רבי", "נולד", "רב", "יהודה", "כשמת", "רב", "יהודה", "נולד", "רבא", "כשמת", "רבא", "נולד", "רב", "אשי", "ללמדך", "שאין", "צדיק", "נפטר", "מן", "העולם", "עד", "שנברא", "צדיק", "כמותו", "שנאמר", "(קהלת", "א,", "ה)", "וזרח", "השמש", "ובא", "השמש", "עד", "שלא", "כבתה", "שמשו", "של", "עלי", "זרחה", "שמשו", "של", "שמואל", "הרמתי", "שנאמר", "(שמואל", "א", "ג,", "ג)", "ונר", "אלהים", "טרם", "יכבה", "ושמואל", "שוכב", "וגו'"]

def succession (a b : Person) :=
  (a = «rabbi-akiva» ∧ b = «rabi») ∨ (a = «rabi» ∧ b = «rav-yehudah-b-yechezkel») ∨ (a = «rav-yehudah-b-yechezkel» ∧ b = «rava») ∨ (a = «rava» ∧ b = «rav-ashi»)
def noGap (born died : Person → Nat) := ∀ x y, succession x y → born y ≤ died x

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  if p = «rabi» then decide ((words.drop 6).take 1 = ["רבי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 2 = ["רב", "אשי"]) else
  if p = «eli» then decide ((words.drop 45).take 1 = ["עלי"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 49).take 2 = ["שמואל", "הרמתי"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 4).take 3 = ["עקיבא", "נולד", "רבי"] ∧
     (words.drop 7).take 5 = ["כשמת", "רבי", "נולד", "רב", "יהודה"] ∧
     (words.drop 12).take 5 = ["כשמת", "רב", "יהודה", "נולד", "רבא"] ∧
     (words.drop 17).take 5 = ["כשמת", "רבא", "נולד", "רב", "אשי"]) ∧
    ((succession «rabi» p ∧ succession p «rava») ↔ p = «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  have h : «rabi» ≠ «rabbi-akiva» := by decide
  have j : «rabi» ≠ «rav-yehudah-b-yechezkel» := by decide
  have k : «rabi» ≠ «rava» := by decide
  unfold succession
  grind

theorem consequence (b d : Person → Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 23).take 9 = ["שאין", "צדיק", "נפטר", "מן", "העולם", "עד", "שנברא", "צדיק", "כמותו"] ∧
     (words.drop 40).take 11 = ["עד", "שלא", "כבתה", "שמשו", "של", "עלי", "זרחה", "שמשו", "של", "שמואל", "הרמתי"]) ∧
    (noGap b d → b «rabi» ≤ d «rabbi-akiva» ∧ b «rav-yehudah-b-yechezkel» ≤ d «rabi» ∧ b «rava» ≤ d «rav-yehudah-b-yechezkel» ∧ b «rav-ashi» ≤ d «rava») := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨h _ _ (Or.inl ⟨rfl,rfl⟩),h _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩)),h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),h _ _ (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))⟩

end Talmud.TheSuccessionFromAkivaToAshi
