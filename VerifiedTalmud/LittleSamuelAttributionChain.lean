import VerifiedTalmud.Catalog
/-! 11a:5. Two learning steps from Rabbi Meir reach Shecaniah by way of Shmuel the Small. The verse then makes Ezra the addressee, not another learning step. In this passage’s local graph only Shmuel the Small learns directly from a speaker whose words are addressed to Ezra. -/
namespace Talmud.LittleSamuelAttributionChain
open Catalog

def words : List String := ["ור\"מ", "מהיכא", "גמיר", "לה", "משמואל", "הקטן", "ושמואל", "הקטן", "מהיכא", "גמיר", "לה", "משכניה", "בן", "יחיאל", "דכתיב", "(עזרא", "י,", "ב)", "ויען", "שכניה", "בן", "יחיאל", "מבני", "עילם", "ויאמר", "לעזרא", "אנחנו", "מעלנו", "באלהינו", "ונושב", "נשים", "נכריות", "מעמי", "הארץ", "ועתה", "יש", "מקוה", "לישראל", "על", "זאת"]

inductive Link where | meir | samuel | shecaniah | ezra deriving DecidableEq
def learned : Link → Option Link
  | .meir => some .samuel
  | .samuel => some .shecaniah
  | _ => none
def addressed : Link → Option Link
  | .shecaniah => some .ezra
  | _ => none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-the-little» then decide ((words.drop 4).take 2 = ["משמואל", "הקטן"]) else
  if p = «ezra» then decide ((words.drop 25).take 1 = ["לעזרא"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-the-little» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 4).take 10 = ["משמואל", "הקטן", "ושמואל", "הקטן", "מהיכא", "גמיר", "לה", "משכניה", "בן", "יחיאל"] ∧
     (words.drop 24).take 2 = ["ויאמר", "לעזרא"]) ∧
    ((learned .meir).bind learned = some .shecaniah ∧ learned .shecaniah = none ∧ addressed .shecaniah = some .ezra) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Link) :
    (inPassage «shmuel-the-little» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 4).take 10 = ["משמואל", "הקטן", "ושמואל", "הקטן", "מהיכא", "גמיר", "לה", "משכניה", "בן", "יחיאל"] ∧
     (words.drop 24).take 2 = ["ויאמר", "לעזרא"]) ∧
    (((learned x).bind addressed = some .ezra) ↔ x = .samuel) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LittleSamuelAttributionChain
