import VerifiedTalmud.Catalog
/-! 65a:13–14. Value 1 stands for sleep and 2 for study. Rabbi Shimon ben Lakish speaks of the moon; the model takes that as the night. He answers his daughter that long days are coming in which there will be much sleep. Let now and later be the two amounts. -/
namespace Talmud.NightForSleepOrStudy
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יהודה", "לא", "איברי", "ליליא", "אלא", "לשינתא", "א\"ר", "שמעון", "בן", "לקיש", "לא", "איברי", "סיהרא", "אלא", "לגירסא", "אמרי", "ליה", "לר'", "זירא", "מחדדן", "שמעתך", "אמר", "להו", "דיממי", "נינהו"]
def paragraph14 : List String := ["אמרה", "ליה", "ברתיה", "דרב", "חסדא", "לרב", "חסדא", "לא", "בעי", "מר", "מינם", "פורתא", "אמר", "לה", "השתא", "אתו", "יומי", "דאריכי", "וקטיני", "ונינום", "טובא"]

def words : List String := paragraph13 ++ paragraph14
abbrev nightFor (p : Person) : Nat := if p = «rav-yehudah-b-yechezkel» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 2 = ["זירא", "מחדדן"]) else
  if p = «rav-chisda» then decide ((words.drop 32).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["לא", "איברי", "ליליא", "אלא", "לשינתא"] ∧
     (words.drop 12).take 5 = ["לא", "איברי", "סיהרא", "אלא", "לגירסא"]) ∧
    (nightFor «rav-yehudah-b-yechezkel» = 1 ∧ nightFor «rabbi-shimon-b-lakish» = 2 ∧ nightFor «rav-yehudah-b-yechezkel» ≠ nightFor «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (now extra later : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 41).take 7 = ["השתא", "אתו", "יומי", "דאריכי", "וקטיני", "ונינום", "טובא"]) ∧
    (now + extra = later → 0 < extra → now < later) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NightForSleepOrStudy
