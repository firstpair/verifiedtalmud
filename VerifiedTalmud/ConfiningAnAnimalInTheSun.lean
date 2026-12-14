import VerifiedTalmud.Catalog
/-! 76b:16–17. The flags mark each one’s ruling of liability. Rav Aḥa bar Rav has no catalog entry and is not linked. The first flag marks liability for confining in the more lenient domain, murder; the second marks the stricter domain of damages, where the unwitting is treated as the intentional. -/
namespace Talmud.ConfiningAnAnimalInTheSun
open Catalog

def paragraph16 : List String := ["ההוא", "גברא", "דמצמצמא", "לחיותה", "דחבריה", "בשימשא", "ומתה", "רבינא", "מחייב", "רב", "אחא", "בר", "רב", "פטר"]
def paragraph17 : List String := ["רבינא", "מחייב", "קל", "וחומר", "ומה", "רוצח", "שלא", "עשה", "בו", "שוגג", "כמזיד", "ואונס", "כרצון", "חייב", "בו", "את", "המצמצם"]

def words : List String := paragraph16 ++ paragraph17
abbrev disagree (ravinaLiable ahaLiable : Bool) := ravinaLiable != ahaLiable
abbrev kalVahomer (lenientLiable stricterDomain : Bool) := lenientLiable && stricterDomain

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 6).take 3 = ["ומתה", "רבינא", "מחייב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 7).take 7 = ["רבינא", "מחייב", "רב", "אחא", "בר", "רב", "פטר"]) ∧
    (disagree r (!r) = true ∧ disagree r r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 18).take 13 = ["ומה", "רוצח", "שלא", "עשה", "בו", "שוגג", "כמזיד", "ואונס", "כרצון", "חייב", "בו", "את", "המצמצם"]) ∧
    (kalVahomer true s = s ∧ kalVahomer false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConfiningAnAnimalInTheSun
