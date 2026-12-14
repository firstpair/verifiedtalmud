import VerifiedTalmud.Catalog
/-! 14b:6–7. The flags mark Jeremiah’s presence and the compassion of women. The school of Rabbi Sheila: women are compassionate, so he hoped for a milder prophecy. The flags mark the return of the ten tribes and a prophecy that the Jubilee would lapse. Jeremiah was away returning them, so the Jubilee could still apply. -/
namespace Talmud.JosiahSentToHuldah
open Catalog

def paragraph6 : List String := ["ויאשיה", "גופיה", "היכי", "שביק", "ירמיה", "ומשדר", "לגבה", "אמרי", "דבי", "רבי", "שילא", "מפני", "שהנשים", "רחמניות", "הן"]
def paragraph7 : List String := ["ר'", "יוחנן", "אמר", "ירמיה", "לא", "הוה", "התם", "שהלך", "להחזיר", "עשרת", "השבטים", "ומנלן", "דאהדור", "דכתיב", "(יחזקאל", "ז,", "יג)", "כי", "המוכר", "אל", "הממכר", "לא", "ישוב", "אפשר", "יובל", "בטל", "ונביא", "מתנבא", "עליו", "שיבטל", "אלא", "מלמד", "שירמיה", "החזירן"]

def words : List String := paragraph6 ++ paragraph7
abbrev sentToHuldah (jeremiahPresent womenCompassionate : Bool) := !jeremiahPresent || womenCompassionate
abbrev jubileeInForce (tribesReturned prophesiedLapse : Bool) := tribesReturned || !prophesiedLapse

def inPassage (p : Person) : Bool :=
  if p = «josiah» then decide ((words.drop 0).take 2 = ["ויאשיה", "גופיה"]) else
  if p = «jeremiah» then decide ((words.drop 3).take 2 = ["שביק", "ירמיה"]) else
  if p = «rabbi-sheila» then decide ((words.drop 8).take 3 = ["דבי", "רבי", "שילא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["יוחנן", "אמר"]) else
  false

theorem textualCase (j w : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «rabbi-sheila» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["מפני", "שהנשים", "רחמניות", "הן"]) ∧
    (sentToHuldah j true = true ∧ sentToHuldah false w = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «rabbi-sheila» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 8 = ["ירמיה", "לא", "הוה", "התם", "שהלך", "להחזיר", "עשרת", "השבטים"]) ∧
    (jubileeInForce true p = true ∧ jubileeInForce false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JosiahSentToHuldah
