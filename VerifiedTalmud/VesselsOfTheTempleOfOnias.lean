import VerifiedTalmud.Catalog
/-! 52b:2–5. The first flag applies Rabbi’s ruling on the vessels, the second says the thing in question is a priest. The mishna bars priests who served there in any case; the dilemma concerns vessels, which lack awareness. They are forbidden in the Temple, from a verse he had forgotten. With the ruling, vessels are barred like priests; without it only the priests would be penalized. -/
namespace Talmud.VesselsOfTheTempleOfOnias
open Catalog

def paragraph2 : List String := ["בעא", "מיניה", "ר'", "יוסי", "בן", "שאול", "מרבי", "כלים", "ששימשו", "בהן", "בבית", "חוניו", "מהו", "שישתמשו", "בהן", "בבית", "המקדש"]
def paragraph3 : List String := ["וקא", "מיבעיא", "ליה", "אליבא", "דמ\"ד", "בית", "חוניו", "לאו", "בית", "עבודת", "כוכבים", "היא", "דתנן", "כהנים", "ששימשו", "בבית", "חוניו", "לא", "ישמשו", "במקדש", "שבירושלים", "ואינו", "צריך", "לומר", "לדבר", "אחר"]
def paragraph4 : List String := ["כהנים", "הוא", "דקנסינהו", "רבנן", "משום", "דבני", "דעה", "נינהו", "אבל", "כלים", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph5 : List String := ["א\"ל", "אסורים", "הן", "ומקרא", "היה", "בידינו", "ושכחנוהו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev barredFromTemple (rabbiRuling isPriest : Bool) : Bool := isPriest || rabbiRuling

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 0).take 6 = ["בעא", "מיניה", "ר'", "יוסי", "בן", "שאול"]) else
  if p = «rabi» then decide ((words.drop 6).take 2 = ["מרבי", "כלים"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 30).take 7 = ["כהנים", "ששימשו", "בבית", "חוניו", "לא", "ישמשו", "במקדש"]) ∧
    (barredFromTemple r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 59).take 6 = ["אסורים", "הן", "ומקרא", "היה", "בידינו", "ושכחנוהו"]) ∧
    (barredFromTemple true false = true ∧ barredFromTemple false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselsOfTheTempleOfOnias
