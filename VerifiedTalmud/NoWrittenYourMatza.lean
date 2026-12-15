import VerifiedTalmud.Catalog
/-! 38a:1–4. For Rabbi Meir it does not, for the Rabbis it does; likewise a citron of second tithe on Sukkot. The flags mark Rabbi Meir’s view and second-tithe matza. Dough has “your dough” and the citron “for yourselves”, but no verse says “your matza”, so ownership should not be required for matza. The flags mark a verse saying “yours” and Rabbi Meir’s view. -/
namespace Talmud.NoWrittenYourMatza
open Catalog

def paragraph1 : List String := ["מצות", "של", "מעשר", "שני", "לדברי", "ר'", "מאיר", "אין", "אדם", "יוצא", "בה", "ידי", "חובתו", "בפסח", "לדברי", "חכמי'", "יוצא", "בה", "ידי", "חובתו", "בפסח"]
def paragraph2 : List String := ["אתרוג", "של", "מעשר", "שני", "לדברי", "ר'", "מאיר", "אין", "יוצא", "בו", "ידי", "חובתו", "ביום", "טוב", "לדברי", "חכמים", "אדם", "יוצא", "בו", "ידי", "חובתו", "ביום", "טוב"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "פפא", "בשלמא", "עיסה", "דכתיב", "(במדבר", "טו,", "כ)", "עריסותיכם", "משלכם"]
def paragraph4 : List String := ["אתרוג", "נמי", "דכתיב", "(ויקרא", "כג,", "מ)", "ולקחתם", "לכם", "לכם", "משלכם", "יהא", "אלא", "מצה", "מי", "כתיב", "מצתכם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev fulfills (meirView secondTithe : Bool) : Bool := !(meirView && secondTithe)
abbrev needsOwn (writtenYours meirView : Bool) : Bool := writtenYours && meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 3 = ["מאיר", "אין", "אדם"]) else
  if p = «rav-pappa» then decide ((words.drop 46).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 7 = ["לדברי", "חכמי'", "יוצא", "בה", "ידי", "חובתו", "בפסח"]) ∧
    (fulfills true true = false ∧ fulfills false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 67).take 5 = ["אלא", "מצה", "מי", "כתיב", "מצתכם"]) ∧
    (needsOwn false m = false ∧ needsOwn true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NoWrittenYourMatza
