import VerifiedTalmud.Catalog
/-! 34a:1–2. The flags mark that the bailee paid and that the deposit was stolen. It is as though the owner said: when it is stolen and you pay me, it is yours from before. The flags mark the fleece and the offspring. Both are excluded from the transfer. -/
namespace Talmud.StolenDepositAndFleeceAndOffspring
open Catalog

def paragraph1 : List String := ["מי", "יימר", "דמגנבא", "ואם", "תימצי", "לומר", "דמגנבא", "מי", "יימר", "דמשתכח", "גנב", "ואי", "משתכח", "גנב", "מי", "יימר", "דמשלם", "דלמא", "מודי", "ומפטר", "אמר", "רבא", "נעשה", "כאומר", "לו", "לכשתגנב", "ותרצה", "ותשלמני", "הרי", "פרתי", "קנויה", "לך", "מעכשיו"]
def paragraph2 : List String := ["מתקיף", "לה", "ר'", "זירא", "אי", "הכי", "אפי'", "גיזותיה", "וולדותיה", "נמי", "אלמה", "תניא", "חוץ", "מגיזותיה", "וולדותיה", "אלא", "אמר", "ר'", "זירא", "נעשה", "כאומר", "לו", "חוץ", "מגיזותיה", "וולדותיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev bailee_gets (paid stolen : Bool) : Bool := paid && stolen
abbrev excluded (fleece offspring : Bool) : Bool := fleece || offspring

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  if p = «rav-zera» then decide ((words.drop 36).take 1 = ["זירא"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 3 = ["לכשתגנב", "ותרצה", "ותשלמני"]) ∧
    (bailee_gets p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (f o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 45).take 3 = ["חוץ", "מגיזותיה", "וולדותיה"]) ∧
    (excluded f o = false ↔ f = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.StolenDepositAndFleeceAndOffspring
