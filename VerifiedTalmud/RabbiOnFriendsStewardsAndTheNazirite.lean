import VerifiedTalmud.Catalog
/-! 63a:15–17. Rabbi (Yehuda HaNasi) warns against many friends at home and against a steward: had Potiphar not appointed Joseph steward, that affair would not have happened. The flags mark many friends and a steward. Rabbi says: whoever sees a sota in her disgrace should abstain from wine. The first flag marks seeing her, the second drinking wine. -/
namespace Talmud.RabbiOnFriendsStewardsAndTheNazirite
open Catalog

def paragraph15 : List String := ["תניא", "ר'", "אומר", "לעולם", "אל", "ירבה", "אדם", "רעים", "בתוך", "ביתו", "שנא'", "(משלי", "יח,", "כד)", "איש", "רעים", "להתרועע"]
def paragraph16 : List String := ["תניא", "ר'", "אומר", "אל", "ימנה", "אדם", "אפטרופוס", "בתוך", "ביתו", "שאלמלי", "לא", "מינה", "פוטיפר", "את", "יוסף", "אפטרופוס", "בתוך", "ביתו", "לא", "בא", "לאותו", "דבר"]
def paragraph17 : List String := ["תניא", "ר'", "אומר", "למה", "נסמכה", "פרשת", "נזיר", "לפרשת", "סוטה", "לומר", "לך", "שכל", "הרואה", "סוטה", "בקלקולה", "יזיר", "עצמו", "מן", "היין"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev advice (p : Person) (manyFriends steward : Bool) : Bool := decide (p = «rabi») && !manyFriends && !steward
abbrev abstains (sawSota : Bool) (wine : Bool) : Bool := !(sawSota && wine)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["ר'", "אומר"]) else
  if p = «potiphar» then decide ((words.drop 29).take 1 = ["פוטיפר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «potiphar» = true ∧
     (words.drop 26).take 7 = ["שאלמלי", "לא", "מינה", "פוטיפר", "את", "יוסף", "אפטרופוס"]) ∧
    (advice «rabi» f true = false ∧ advice «rabi» false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «potiphar» = true ∧
     (words.drop 50).take 8 = ["שכל", "הרואה", "סוטה", "בקלקולה", "יזיר", "עצמו", "מן", "היין"]) ∧
    (abstains true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RabbiOnFriendsStewardsAndTheNazirite
