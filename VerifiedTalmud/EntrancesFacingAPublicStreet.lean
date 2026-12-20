import VerifiedTalmud.Catalog
/-! 60a:8. Rabbi Yoḥanan reads Balaam’s observation as referring to the nonalignment of entrances. Compare a shared courtyard with an open street, holding the proposed alignment fixed. In the passage’s argument the occupants already take precautions against passersby. Measure only whether a new class of exposure arises, without estimating the number of observers. -/
namespace Talmud.EntrancesFacingAPublicStreet
open Catalog

def words : List String := ["אבל", "פותח", "הוא", "לרה\"ר", "פתח", "כנגד", "פתח:", "דאמר", "ליה", "סוף", "סוף", "הא", "בעית", "אצטנועי", "מבני", "רה\"ר:"]
def context60ap5 : List String := ["גמ׳", "מנהני", "מילי", "א\"ר", "יוחנן", "דאמר", "קרא", "(במדבר", "כד,", "ב)", "וישא", "בלעם", "את", "עיניו", "וירא", "את", "ישראל", "שוכן", "לשבטיו", "מה", "ראה", "ראה", "שאין", "פתחי", "אהליהם", "מכוונין", "זה", "לזה", "אמר", "ראוין", "הללו", "שתשרה", "עליהם", "שכינה:"]
def context60ap4 : List String := ["מתני׳", "לא", "יפתח", "אדם", "לחצר", "השותפין", "פתח", "כנגד", "פתח", "וחלון", "כנגד", "חלון", "היה", "קטן", "לא", "יעשנו", "גדול", "אחד", "לא", "יעשנו", "שנים", "אבל", "פותח", "הוא", "לרה\"ר", "פתח", "כנגד", "פתח", "וחלון", "כנגד", "חלון", "היה", "קטן", "עושה", "אותו", "גדול", "ואחד", "עושה", "אותו", "שנים:"]


def extraExposure (publicRoad opposite : Bool) := opposite && !publicRoad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context60ap5.drop 3).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «balaam» then decide ((context60ap5.drop 10).take 2 = ["וישא", "בלעם"]) else
  false

theorem courtyard (faces : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «balaam» = true ∧
     (context60ap4.drop 1).take 5 = ["לא", "יפתח", "אדם", "לחצר", "השותפין"] ∧
     (words.drop 0).take 7 = ["אבל", "פותח", "הוא", "לרה\"ר", "פתח", "כנגד", "פתח:"]) ∧
    ((extraExposure false faces ≠ extraExposure true faces ↔ faces = true)) := by
  refine ⟨by decide, ?_⟩
  cases faces <;> decide

theorem alreadyGuarded (faces : Bool) :
    ((words.drop 9).take 7 = ["סוף", "סוף", "הא", "בעית", "אצטנועי", "מבני", "רה\"ר:"]) ∧
    (extraExposure true faces = false) := by
  refine ⟨by decide, ?_⟩
  cases faces <;> decide

end Talmud.EntrancesFacingAPublicStreet
