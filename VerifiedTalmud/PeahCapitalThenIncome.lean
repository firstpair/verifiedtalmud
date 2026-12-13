import VerifiedTalmud.Catalog
/-! 1:1:13. Gamliel bar Ininia’s question and the distinction in the answer. Values are in fifths to avoid any assumptions about rounding. -/
namespace Talmud.PeahCapitalThenIncome
open Catalog

def words : List String := ["רִבִּי", "גַמְלִיאֵל", "בֶּן", "אִינִינִִיָּא", "בָּעָא", "קוֹמֵי", "רִבִּי", "מָנָא", "מַה", "חוֹמֶשׁ", "בְּכָל", "שָׁנָה", "וְשָׁנָה.", "לְחָמֵשׁ", "שָׁנִים", "הוּא", "מַפְסִיד", "כּוּלָּא.", "אָמַר", "לֵיהּ", "בַּתְּחִילָּה", "לְקֶרֶן", "מִיכָּן", "וָאֵילַךְ", "לְשָׂכָר."]

def fixedBase (principal years : Nat) := years * principal
def changingBase (principal totalGains : Nat) := principal + totalGains

def inPassage (p : Person) : Bool :=
  if p = «rebbi-gamliel-b-ininia» then decide ((words.drop 0).take 4 = ["רִבִּי", "גַמְלִיאֵל", "בֶּן", "אִינִינִִיָּא"]) else
  false

theorem exhaustsPrincipal (principal years : Nat) (h : 0 < principal) :
    (inPassage «rebbi-gamliel-b-ininia» = true ∧
     (words.drop 8).take 10 = ["מַה", "חוֹמֶשׁ", "בְּכָל", "שָׁנָה", "וְשָׁנָה.", "לְחָמֵשׁ", "שָׁנִים", "הוּא", "מַפְסִיד", "כּוּלָּא."]) ∧
    (5 * principal ≤ fixedBase principal years ↔ 5 ≤ years) := by
  refine ⟨by decide, ?_⟩
  unfold fixedBase
  constructor
  · intro hs; exact Nat.le_of_mul_le_mul_right hs h
  · intro hs; exact Nat.mul_le_mul_right principal hs

theorem preservation (principal gains : Nat) :
    (inPassage «rebbi-gamliel-b-ininia» = true ∧
     (words.drop 20).take 5 = ["בַּתְּחִילָּה", "לְקֶרֶן", "מִיכָּן", "וָאֵילַךְ", "לְשָׂכָר."]) ∧
    (5 * (principal + gains) - changingBase principal gains = 4 * principal + 4 * gains) := by
  refine ⟨by decide, ?_⟩
  unfold changingBase
  omega

end Talmud.PeahCapitalThenIncome
