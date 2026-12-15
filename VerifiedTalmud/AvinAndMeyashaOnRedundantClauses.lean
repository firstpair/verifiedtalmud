import VerifiedTalmud.Catalog
/-! 138b:5–6. The first flag marks the law of the first shearing, the second a dissenting view (Rabbi Ilai) that limits it to the Land. Elsewhere the phrase is unnecessary; it is needed only for the first shearing, to exclude that view. Rabbi Avin is left unnamed because the catalog cannot tell which Rabbi Avin this is. The first flag marks the law of a mother and its offspring, the second that it is written among sacrificial matters. Only there might one think it applies only while there are sacrifices. -/
namespace Talmud.AvinAndMeyashaOnRedundantClauses
open Catalog

def paragraph5 : List String := ["גמ׳", "רבי", "אבין", "ור'", "מיישא", "חד", "אמר", "כל", "היכא", "דתנן", "בארץ", "ובחו\"ל", "שלא", "לצורך", "לבד", "מראשית", "הגז", "לאפוקי", "מדר'", "אלעאי", "דאמר", "ראשית", "הגז", "אינו", "נוהג", "אלא", "בארץ"]
def paragraph6 : List String := ["וחד", "אמר", "כל", "היכא", "דתנן", "בפני", "הבית", "ושלא", "בפני", "הבית", "שלא", "לצורך", "לבד", "מאותו", "ואת", "בנו", "סלקא", "דעתך", "אמינא", "הואיל", "ובענינא", "דקדשים", "כתיב", "בזמן", "דאיכא", "קדשים", "ננהוג", "בזמן", "דליכא", "קדשים", "לא", "ננהוג", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsLandClause (firstShearing dissent : Bool) : Bool := firstShearing && dissent
abbrev needsTempleClause (motherAndYoung sacrificial : Bool) : Bool := motherAndYoung && sacrificial

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meyasha» then decide ((words.drop 3).take 2 = ["ור'", "מיישא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meyasha» = true ∧
     (words.drop 14).take 3 = ["לבד", "מראשית", "הגז"]) ∧
    (needsLandClause false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-meyasha» = true ∧
     (words.drop 39).take 4 = ["לבד", "מאותו", "ואת", "בנו"]) ∧
    (needsTempleClause true true = true ∧ needsTempleClause false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvinAndMeyashaOnRedundantClauses
