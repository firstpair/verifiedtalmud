import VerifiedTalmud.Catalog
/-! 118a:10–11. Providing a person’s food is as hard as splitting the Red Sea, since “Who gives food to all flesh” is next to “Who divided the Red Sea”. The first flag is sustenance; the second blocked orifices. Rabbi Elazar ben Azarya says blocked orifices are as hard as the day of death and as splitting the Red Sea; neither case, no comparison. -/
namespace Talmud.HardAsSplittingTheSea
open Catalog

def paragraph10 : List String := ["אמר", "רב", "שיזבי", "משמיה", "דרבי", "אלעזר", "בן", "עזריה", "קשין", "מזונותיו", "של", "אדם", "כקריעת", "ים", "סוף", "דכתיב", "(תהלים", "קלו,", "כה)", "נותן", "לחם", "לכל", "בשר", "וסמיך", "ליה", "לגוזר", "ים", "סוף", "לגזרים"]
def paragraph11 : List String := ["אמר", "ר\"א", "בן", "עזריה", "קשין", "נקביו", "של", "אדם", "כיום", "המיתה", "וכקריעת", "ים", "סוף", "שנאמר", "(ישעיהו", "נא,", "יד)", "מהר", "צועה", "להפתח", "וכתיב", "בתרי'", "רוגע", "הים", "ויהמו", "גליו"]

def words : List String := paragraph10 ++ paragraph11
abbrev hardAsTheSea (sustenance orifices : Bool) := sustenance || orifices

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "שיזבי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 30).take 3 = ["ר\"א", "בן", "עזריה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 8).take 7 = ["קשין", "מזונותיו", "של", "אדם", "כקריעת", "ים", "סוף"]) ∧
    (hardAsTheSea true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 33).take 6 = ["קשין", "נקביו", "של", "אדם", "כיום", "המיתה"]) ∧
    (hardAsTheSea s true = true ∧ hardAsTheSea false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HardAsSplittingTheSea
