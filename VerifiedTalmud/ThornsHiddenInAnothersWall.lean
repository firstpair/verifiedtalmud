import VerifiedTalmud.Catalog
/-! 30a:11–12. The first flag marks a sound wall, the second that the thorns fell into the public domain and caused damage. In the baraita’s case the wall is unsound and the one who hid the thorns is liable. Rabbi Yoḥanan limits the baraita to a shaky wall; when the wall was sound the one who hid the thorns is exempt and the wall’s owner is liable. -/
namespace Talmud.ThornsHiddenInAnothersWall
open Catalog

def paragraph11 : List String := ["ת\"ר", "המצניע", "קוצותיו", "וזכוכיותיו", "לתוך", "כותל", "של", "חבירו", "ובא", "בעל", "כותל", "וסתר", "כותלו", "ונפל", "לרה\"ר", "והזיקו", "חייב", "המצניע"]
def paragraph12 : List String := ["א\"ר", "יוחנן", "לא", "שנו", "אלא", "בכותל", "רעוע", "אבל", "בכותל", "בריא", "המצניע", "פטור", "וחייב", "בעל", "הכותל"]

def words : List String := paragraph11 ++ paragraph12
abbrev hiderLiable (soundWall fellToPublic : Bool) : Bool := fellToPublic && !soundWall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 10 = ["ובא", "בעל", "כותל", "וסתר", "כותלו", "ונפל", "לרה\"ר", "והזיקו", "חייב", "המצניע"]) ∧
    (hiderLiable false true = true ∧ hiderLiable s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["אבל", "בכותל", "בריא", "המצניע", "פטור"]) ∧
    (hiderLiable true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThornsHiddenInAnothersWall
