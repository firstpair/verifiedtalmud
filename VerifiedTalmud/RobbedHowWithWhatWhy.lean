import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:1–2. He would have asked how, with what and why the man was “kava” — the answers reveal that it means robbery. The flags mark the three questions. The maidservant of Rabbi Yehuda HaNasi’s house used it of Sages entering in groups with gaps between them, i.e., intermittently. -/
namespace Talmud.RobbedHowWithWhatWhy
open Catalog

def paragraph1 : List String := ["קבען", "פלניא", "לא", "הוה", "ידע", "מאי", "קאמר", "ליה", "אתא", "שאיל", "בי", "מדרשא", "(אמר", "ליה", "גזלן", "אמר", "לך", "דכתיב", "(מלאכי", "ג,", "ח)", "היקבע", "אדם", "אלהים", "וגו'", "א\"ל", "רבא", "מברניש", "לרב", "אשי", "אי", "הואי", "התם", "הוה", "אמינא", "ליה", "היכי", "קבעך", "במאי", "קבעך", "ואמאי", "קבעך", "וממילא", "הוה", "ידעינא", "ואיהו", "סבר", "מילתא", "דאיסורא", "קאמר", "ליה"]
def paragraph2 : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "סירוגין", "שמעוה", "לאמתא", "דבי", "רבי", "דחזתנהו", "רבנן", "דהוו", "עיילי", "פסקי", "פסקי", "אמרה", "להו", "עד", "מתי", "אתם", "נכנסין", "סירוגין", "סירוגין"]

def words : List String := paragraph1 ++ paragraph2
abbrev wouldHaveLearned (askedHow askedWithWhat askedWhy : Bool) := askedHow && askedWithWhat && askedWhy
abbrev seirugin (comingInGroups gapsBetween : Bool) := comingInGroups && gapsBetween

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((words.drop 26).take 2 = ["רבא", "מברניש"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 2 = ["לרב", "אשי"]) else
  if p = «rabi» then decide ((words.drop 59).take 2 = ["דבי", "רבי"]) else
  false

theorem textualCase (h w y : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 36).take 6 = ["היכי", "קבעך", "במאי", "קבעך", "ואמאי", "קבעך"]) ∧
    (wouldHaveLearned h w y = true ↔ h = true ∧ w = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> cases y <;> decide

theorem consequence (g p : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 69).take 6 = ["עד", "מתי", "אתם", "נכנסין", "סירוגין", "סירוגין"]) ∧
    (seirugin g p = true ↔ g = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

end Talmud.RobbedHowWithWhatWhy
