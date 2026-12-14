import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:1–2. Count the tablets, the daily offering, the breach, the burning by Apostomos, and the image. The paragraph does not say who set up the image. The decree in the wilderness, the two destructions, Beitar and the plowing make five. -/
namespace Talmud.CalamitiesOfTammuzAndAv
open Catalog

def paragraph1 : List String := ["נשתברו", "הלוחות", "ובטל", "התמיד", "והובקעה", "העיר", "ושרף", "אפוסטמוס", "את", "התורה", "והעמיד", "צלם", "בהיכל"]
def paragraph2 : List String := ["בתשעה", "באב", "נגזר", "על", "אבותינו", "שלא", "יכנסו", "לארץ", "וחרב", "הבית", "בראשונה", "ובשניה", "ונלכדה", "ביתר", "ונחרשה", "העיר"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «apostomos» then decide ((words.drop 7).take 1 = ["אפוסטמוס"]) else
  false

theorem textualCase (l d c t i : Nat) :
    (inPassage «apostomos» = true ∧
     (words.drop 0).take 13 = ["נשתברו", "הלוחות", "ובטל", "התמיד", "והובקעה", "העיר", "ושרף", "אפוסטמוס", "את", "התורה", "והעמיד", "צלם", "בהיכל"]) ∧
    (l = 1 → d = 1 → c = 1 → t = 1 → i = 1 → l + d + c + t + i = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n s : Nat) :
    (inPassage «apostomos» = true ∧
     (words.drop 21).take 8 = ["וחרב", "הבית", "בראשונה", "ובשניה", "ונלכדה", "ביתר", "ונחרשה", "העיר"]) ∧
    (n = 1 + 2 + 1 + 1 → s = 5 → n = s ∧ n + s = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CalamitiesOfTammuzAndAv
