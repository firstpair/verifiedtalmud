import VerifiedTalmud.Catalog
/-! 43a:7. Rabba bar bar Ḥana quotes Rabbi Yehoshua ben Levi, who was following Rabbi Elazar HaKappar. The last person in the chain is the finder. He said nothing to the minor and asked the adult to revoke the ring’s status. The sequence records requests, independent of the eventual response. -/
namespace Talmud.DragonRingAndTheTwoEncounters
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יהושע", "בן", "לוי", "פעם", "אחת", "הייתי", "מהלך", "אחר", "ר'", "אלעזר", "הקפר", "בריבי", "בדרך", "ומצא", "שם", "טבעת", "ועליה", "צורת", "דרקון", "ומצא", "עובד", "כוכבים", "קטן", "ולא", "אמר", "לו", "כלום", "מצא", "עובד", "כוכבים", "גדול", "ואמר", "לו", "בטלה", "ולא", "בטלה", "סטרו", "ובטלה"]

abbrev reportChain : List Person := [«rabbah-bar-bar-chanah»,«rabbi-yehoshua-b-levi»,«rabbi-elazar-hakappar»]
abbrev requests : List Bool := [false,true]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 15).take 3 = ["ר'", "אלעזר", "הקפר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 0).take 10 = ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יהושע", "בן", "לוי"] ∧
     (words.drop 22).take 4 = ["טבעת", "ועליה", "צורת", "דרקון"]) ∧
    (reportChain.take 2 = [«rabbah-bar-bar-chanah»,«rabbi-yehoshua-b-levi»] ∧ reportChain.getLast? = some «rabbi-elazar-hakappar») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 29).take 5 = ["קטן", "ולא", "אמר", "לו", "כלום"] ∧
     (words.drop 37).take 4 = ["גדול", "ואמר", "לו", "בטלה"]) ∧
    (requests.head? = some false ∧ requests.getLast? = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DragonRingAndTheTwoEncounters
