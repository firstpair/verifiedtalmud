import VerifiedTalmud.Catalog
/-! 40b:7. Treat the two occurrences separately, assigning the first to the community and the second to the anointed priest. The Day of Atonement bull is absent from this pair. Rabbi’s reading supporting Rav Pappa includes the bull explicitly. For Rabbi Yishmael distinguish two express referents from a third case reached by inference. The transfer itself is an explicit premise. -/
namespace Talmud.TwoOccurrencesOfTheBull
open Catalog

def words : List String := ["אלא", "מה", "ת\"ל", "לפר", "זה", "פר", "העלם", "דבר", "של", "צבור", "לפר", "זה", "פר", "כהן", "משיח"]
def context40bp6 : List String := ["א\"ר", "ישמעאל", "ק\"ו", "ומה", "במקום", "שלא", "הושוה", "קרבן", "לקרבן", "השוה", "מעשים", "למעשים", "מקום", "שהשוה", "קרבן", "לקרבן", "אינו", "דין", "שישוה", "מעשה", "למעשה"]
def context40bp5 : List String := ["תניא", "כוותיה", "דרב", "פפא", "ועשה", "כאשר", "עשה", "מה", "ת\"ל", "לפר", "לרבות", "פר", "יום", "הכפורים", "לכל", "מה", "שאמור", "בענין", "דברי", "רבי"]


inductive Bull where
  | community | anointed | day
  deriving DecidableEq
def assigned (second : Bool) : Bull := if second then .anointed else .community

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context40bp6.drop 1).take 1 = ["ישמעאל"]) else
  if p = «rabi» then decide ((context40bp5.drop 19).take 1 = ["רבי"]) else
  if p = «rav-pappa» then decide ((context40bp5.drop 2).take 2 = ["דרב", "פפא"]) else
  false

theorem distinctReferents (second : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 7 = ["לפר", "זה", "פר", "העלם", "דבר", "של", "צבור"] ∧
     (words.drop 10).take 5 = ["לפר", "זה", "פר", "כהן", "משיח"]) ∧
    (assigned second ≠ assigned (!second) ∧ assigned second ≠ .day) := by
  refine ⟨by decide, ?_⟩
  cases second <;> decide

theorem anotherRoute (applies : Bull → Prop) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (context40bp5.drop 10).take 4 = ["לרבות", "פר", "יום", "הכפורים"] ∧
     (context40bp6.drop 12).take 4 = ["מקום", "שהשוה", "קרבן", "לקרבן"] ∧
     (words.drop 10).take 5 = ["לפר", "זה", "פר", "כהן", "משיח"]) ∧
    ((applies .community → applies .anointed) → (applies .anointed → applies .day) → applies (assigned false) → applies .day) := by
  refine ⟨by decide, ?_⟩
  intro first second initial
  exact second (first initial)

end Talmud.TwoOccurrencesOfTheBull
