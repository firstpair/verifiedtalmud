import VerifiedTalmud.Catalog
/-! 104b:3–4. Ink, arsenic, red paint, gum, and vitriol, which Rabba bar bar Ḥana in Shmuel’s name explains as cobbler’s black. The first flag marks a substance that leaves a mark, the second that the mark lasts; lead, soot and ink pass. Rabbi Ḥananya in the same paragraph is left unnamed: the catalog has several of that name. -/
namespace Talmud.InksThatMakeAMark
open Catalog

def paragraph3 : List String := ["גמ׳", "דיו", "דיותא", "סם", "סמא", "סקרא", "אמר", "רבה", "בר", "בר", "חנה", "סקרתא", "שמה", "קומוס", "קומא", "קנקנתום", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "שמואל", "חרתא", "דאושכפי:"]
def paragraph4 : List String := ["ובכל", "דבר", "שהוא", "רושם:", "לאתויי", "מאי", "לאתויי", "הא", "דתני", "רבי", "חנניא", "כתבו", "במי", "טריא", "ואפצא", "כשר", "תני", "ר'", "חייא", "כתבו", "באבר", "בשחור", "ובשיחור", "כשר:"]

def words : List String := paragraph3 ++ paragraph4
abbrev namedInks : List String := ["דיו", "סם", "סקרא", "קומוס", "קנקנתום"]
abbrev validWriting (marks lasting : Bool) := marks && lasting

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 6).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 42).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 6 = ["קנקנתום", "אמר", "רבה", "בר", "בר", "חנה"]) ∧
    (namedInks.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 44).take 4 = ["כתבו", "באבר", "בשחור", "ובשיחור"]) ∧
    (validWriting m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.InksThatMakeAMark
