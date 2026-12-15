import VerifiedTalmud.Catalog
/-! 3a:1–3. The flags mark that we follow Rabbi Eliezer and that the fruit grows on all waters. Like a vegetable, which grows on all waters, the etrog is tithed by the time it is picked. The flags are as before. He says the etrog is like a tree in every respect, so for him it is not tithed by its picking. ר"א is taken as Rabbi Eliezer because the parallel mishna (Bikkurim 2:6) reads רבי אליעזר; he is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.EtrogLikeVegetableOrTree
open Catalog

def paragraph1 : List String := ["התם", "הא", "קמשמע", "לן", "דדרכיה", "דאתרוג", "כירק", "מה", "ירק", "דרכו", "ליגדל", "על", "כל", "מים", "ובשעת", "לקיטתו", "עישורו", "אף", "אתרוג", "דרכו", "ליגדל", "על", "כל", "מים", "ובשעת", "לקיטתו", "עישורו"]
def paragraph2 : List String := ["והא", "דתנן", "כוי", "יש", "בו", "דרכים", "שוה", "לחיה", "ויש", "בו", "דרכים", "שוה", "לבהמה", "ויש", "בו", "דרכים", "שוה", "לחיה", "ולבהמה", "ויש", "בו", "דרכים", "שאינו", "שוה", "לא", "לחיה", "ולא", "לבהמה", "ניתני", "דברים", "ותו", "הא", "דתנן", "זו", "אחת", "מן", "הדרכים", "ששוו", "גיטי", "נשים", "לשחרורי", "עבדים", "ניתני", "דברים"]
def paragraph3 : List String := ["אלא", "כל", "היכא", "דאיכא", "פלוגתא", "תני", "דרכים", "וכל", "היכא", "דליכא", "פלוגתא", "תני", "דברים", "דיקא", "נמי", "דקתני", "סיפא", "ר\"א", "אומר", "אתרוג", "שוה", "לאילן", "לכל", "דבר", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev titheByPicking (eliezerView needsAllWaters : Bool) : Bool := !eliezerView && needsAllWaters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 88).take 1 = ["ר\"א"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 3 = ["ובשעת", "לקיטתו", "עישורו"]) ∧
    (titheByPicking e w = true ↔ e = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 90).take 5 = ["אתרוג", "שוה", "לאילן", "לכל", "דבר"]) ∧
    (titheByPicking true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EtrogLikeVegetableOrTree
