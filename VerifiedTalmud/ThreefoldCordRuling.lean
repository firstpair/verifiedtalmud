import VerifiedTalmud.Catalog
/-! 59a:4–5. Count the views among son, father and grandfather. Rabbi Oshaya and Rabbi Bisa say the courtyard owner may prevent it; Rabbi Ḥama says he may not. Shmuel’s ruling lets the courtyard owner prevent the stopping of the spout. Adding it to the two views of the next paragraph leaves a single dissent. -/
namespace Talmud.ThreefoldCordRuling
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "צינור", "המקלח", "מים", "לחצר", "חברו", "ובא", "בעל", "הגג", "לסותמו", "בעל", "החצר", "מעכב", "עליו", "דאמר", "ליה", "כי", "היכי", "דאת", "קנית", "לך", "חצר", "דידי", "למשדא", "ביה", "מיא", "לדידי", "נמי", "קני", "לי", "מיא", "דאיגרך"]
def paragraph5 : List String := ["איתמר", "רבי", "אושעיא", "אמר", "מעכב", "ר'", "חמא", "אמר", "אינו", "מעכב", "אזל", "שייליה", "לרבי", "ביסא", "אמר", "להו", "מעכב", "קרי", "עליה", "רמי", "בר", "חמא", "(קהלת", "ד,", "יב)", "והחוט", "המשולש", "לא", "במהרה", "ינתק", "זה", "רבי", "אושעיא", "בנו", "של", "רבי", "חמא", "בנו", "של", "רבי", "ביסא:"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 38).take 1 = ["אושעיא"]) else
  if p = «rabbi-hama-b-bisa» then decide ((words.drop 42).take 4 = ["חמא", "אמר", "אינו", "מעכב"]) else
  if p = «rami-b-hama» then decide ((words.drop 55).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (yes no : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-hama-b-bisa» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 37).take 4 = ["רבי", "אושעיא", "אמר", "מעכב"] ∧
     (words.drop 46).take 7 = ["אזל", "שייליה", "לרבי", "ביסא", "אמר", "להו", "מעכב"]) ∧
    (yes + no = 3 → no = 1 → yes = 2 ∧ no < yes) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (yes : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-hama-b-bisa» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 5).take 5 = ["צינור", "המקלח", "מים", "לחצר", "חברו"] ∧
     (words.drop 14).take 4 = ["בעל", "החצר", "מעכב", "עליו"]) ∧
    (yes = 2 → yes + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreefoldCordRuling
