import VerifiedTalmud.Catalog
/-! 6b:2–3. The flags mark that one follows Rabbi Yehuda and that the area has posts on each side. Lest one think the Rabbis agree with him about throwing, it is a full private domain on his view, for throwing as for carrying. The flags mark that a public road crosses it and that one follows Rabbi Yehuda. He requires diverting the road to the sides; the Rabbis say it is unnecessary. -/
namespace Talmud.RabbiYehudaOnThePublicRoad
open Catalog

def paragraph2 : List String := ["ואמאי", "קרו", "ליה", "גמורה", "מהו", "דתימא", "כי", "פליגי", "רבנן", "עליה", "דרבי", "יהודה", "דלא", "הוי", "רה\"י", "ה\"מ", "לטלטל", "אבל", "לזרוק", "מודו", "ליה", "קמ\"ל:"]
def paragraph3 : List String := ["אמר", "מר", "זו", "היא", "רה\"ר", "למעוטי", "מאי", "למעוטי", "אידך", "דרבי", "יהודה", "דתנן", "רבי", "יהודה", "אומר", "אם", "היתה", "דרך", "רה\"ר", "מפסקתן", "יסלקנה", "לצדדין", "וחכמים", "אומרים", "אינו", "צריך"]

def words : List String := paragraph2 ++ paragraph3
abbrev fullPrivateDomain (followsYehuda postsEachSide : Bool) : Bool := followsYehuda && postsEachSide
abbrev mustDivert (roadCrosses followsYehuda : Bool) : Bool := roadCrosses && followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 1 = ["יהודה"]) else
  false

theorem textualCase (y p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["כי", "פליגי", "רבנן", "עליה", "דרבי", "יהודה"]) ∧
    (fullPrivateDomain y p = true ↔ y = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases p <;> decide

theorem consequence (r y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 2 = ["יסלקנה", "לצדדין"]) ∧
    (mustDivert r y = true ↔ r = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases y <;> decide

end Talmud.RabbiYehudaOnThePublicRoad
