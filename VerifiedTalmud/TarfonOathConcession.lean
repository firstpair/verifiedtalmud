import VerifiedTalmud.Catalog
/-! 103b:12–13. The flag records a false oath. Rabbi Akiva imposes the penalty even without one. A maneh is one hundred dinars. He pays one to each of the two possible victims. -/
namespace Talmud.TarfonOathConcession
open Catalog

def paragraph12 : List String := ["אלא", "לעולם", "ר'", "טרפון", "היא", "ומודה", "ר'", "טרפון", "היכא", "דאישתבע", "מאי", "טעמא", "דאמר", "קרא", "לאשר", "הוא", "לו", "יתננו", "ביום", "אשמתו", "ורבי", "עקיבא", "(דאמר)", "אע\"ג", "דלא", "מישתבע", "קניס"]
def paragraph13 : List String := ["ור'", "טרפון", "מכדי", "היכא", "דמישתבע", "לא", "סגיא", "דלא", "הודה", "מאי", "איריא", "ונשבע", "אפילו", "בלא", "שבועה", "נמי", "דתניא", "מודה", "רבי", "טרפון", "באומר", "לשנים", "גזלתי", "אחד", "מכם", "מנה", "ואיני", "יודע", "איזה", "מכם", "נותן", "לזה", "מנה", "ולזה", "מנה"]

def words : List String := paragraph12 ++ paragraph13
abbrev tarfonRequires (swore : Bool) := swore
abbrev akivaRequires (_swore : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 3).take 1 = ["טרפון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 20).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 2 = ["היכא", "דאישתבע"]) ∧
    (tarfonRequires s ≠ akivaRequires s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 57).take 5 = ["נותן", "לזה", "מנה", "ולזה", "מנה"]) ∧
    (m = 100 → m + m = 200) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TarfonOathConcession
