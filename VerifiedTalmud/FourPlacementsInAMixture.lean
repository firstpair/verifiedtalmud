import VerifiedTalmud.Catalog
/-! 75a:2. In Abaye’s baraita count four per offering when mixed alive and four from the pooled blood after slaughter. Compare the prescribed course before considering what already suffices. Use two positive required amounts and an allocation of the single volume between them. Having enough for both is equivalent to the existence of such a division. -/
namespace Talmud.FourPlacementsInAMixture
open Catalog

def words : List String := ["במה", "דברים", "אמורים", "שנתערבו", "חיין", "אבל", "נתערבו", "שחוטין", "נותן", "ארבע", "מתנות", "מכולן"]
def context75ap1 : List String := ["איתיביה", "אביי", "קרבן", "יחיד", "שנתערב", "בקרבן", "יחיד", "וקרבן", "ציבור", "שנתערב", "בקרבן", "ציבור", "וקרבן", "יחיד", "וקרבן", "ציבור", "שנתערבו", "זה", "בזה", "נותן", "ד'", "מתנות", "מכל", "אחד", "ואחד", "ואם", "נתן", "מתנה", "מכל", "אחד", "יצא", "ואם", "נתן", "ארבע", "מכולן", "יצא"]
def context75ap3 : List String := ["ואם", "נתן", "מתנה", "אחת", "מכולן", "יצא", "רבי", "אומר", "רואין", "את", "המתנה", "אם", "יש", "בה", "כדי", "לזה", "וכדי", "לזה", "כשרה", "ואם", "לאו", "פסולה"]


def prescribed (alive : Bool) (sources : Nat) := if alive then 4 * sources else 4

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context75ap1.drop 1).take 1 = ["אביי"]) else
  if p = «rabi» then decide ((context75ap3.drop 6).take 2 = ["רבי", "אומר"]) else
  false

theorem twoStages (n : Nat) :
    (inPassage «abaye» = true ∧
     (context75ap1.drop 21).take 4 = ["מתנות", "מכל", "אחד", "ואחד"] ∧
     (words.drop 3).take 5 = ["שנתערבו", "חיין", "אבל", "נתערבו", "שחוטין"]) ∧
    (prescribed false n < prescribed true n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [prescribed] <;> omega

theorem amountForBoth (a b total : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     (context75ap3.drop 14).take 4 = ["כדי", "לזה", "וכדי", "לזה"] ∧
     (words.drop 8).take 4 = ["נותן", "ארבע", "מתנות", "מכולן"]) ∧
    ((∃ share, a ≤ share ∧ share ≤ total ∧ b ≤ total-share) ↔ a+b ≤ total) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨s,h,k,m⟩
    omega
  · intro h
    exact ⟨a, by omega, by omega, by omega⟩

end Talmud.FourPlacementsInAMixture
