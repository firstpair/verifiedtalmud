import VerifiedTalmud.Catalog
/-! 111a:18–19. The first flag marks one buried in the Land, the second the stillborn of “my corpses shall arise”. The speaker of 111a:18 reads the verse as limiting resurrection to the Land and applies the other verse to stillborn infants. The first flag marks one in the Land of Israel, the second a Canaanite maidservant. He uses it for Rabbi Abbahu’s teaching that even a Canaanite maidservant in the Land is assured the World-to-Come. Rabbi Abba bar Memel is linked to the catalog entry rebbi-abba-b-rebbi-mamal, whose Hebrew is the same name. -/
namespace Talmud.ResurrectionAndTheLandOfIsrael
open Catalog

def paragraph18 : List String := ["א\"ל", "רבי", "מקרא", "אחר", "אני", "דורש", "(ישעיהו", "מב,", "ה)", "נותן", "נשמה", "לעם", "עליה", "ורוח", "להולכים", "בה", "ואלא", "הכתיב", "נבלתי", "יקומון", "ההוא", "בנפלים", "הוא", "דכתיב"]
def paragraph19 : List String := ["ורבי", "אבא", "בר", "ממל", "האי", "נותן", "נשמה", "לעם", "עליה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדרבי", "אבהו", "דאמר", "ר'", "אבהו", "אפילו", "שפחה", "כנענית", "שבא\"י", "מובטח", "לה", "שהיא", "בת", "העולם", "הבא", "כתיב", "הכא", "לעם", "עליה", "וכתיב", "התם", "(בראשית", "כב,", "ה)", "שבו", "לכם", "פה", "עם", "החמור", "עם", "הדומה", "לחמור"]

def words : List String := paragraph18 ++ paragraph19
abbrev rises (inLand fetus : Bool) : Bool := inLand || fetus
abbrev assured (inLand servant : Bool) : Bool := !servant || inLand

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 24).take 4 = ["ורבי", "אבא", "בר", "ממל"]) else
  if p = «rabbi-abahu» then decide ((words.drop 40).take 3 = ["דאמר", "ר'", "אבהו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["נותן", "נשמה", "לעם", "עליה", "ורוח", "להולכים", "בה"]) ∧
    (rises true f = true ∧ rises false true = true ∧ rises false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 47).take 6 = ["מובטח", "לה", "שהיא", "בת", "העולם", "הבא"]) ∧
    (assured true true = true ∧ assured true s = true ∧ assured false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ResurrectionAndTheLandOfIsrael
