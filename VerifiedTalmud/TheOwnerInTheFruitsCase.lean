import VerifiedTalmud.Catalog
/-! 47b:20, 47b:21. In Rav Yehuda bar Simon’s teaching from Karna’s school a third party’s ox ate the fruit. Taking the yard owner to have accepted broad custody duplicates both verdicts read of the ox owner. Permission determines whether these fruits occupy the injured party’s domain for Tooth. The paired results for the ox owner convey no information about the breadth of custody assumed by the yard owner. -/
namespace Talmud.TheOwnerInTheFruitsCase
open Catalog

def paragraph20 : List String := ["אמרי", "לא", "פטור", "בעל", "השור", "וחייב", "בעל", "השור"]
def paragraph21 : List String := ["ואי", "בעל", "השור"]
def context47bp19 : List String := ["ת\"ש", "דתני", "רב", "יהודה", "בר", "סימון", "בנזקין", "דבי", "קרנא", "הכניס", "פירותיו", "לחצר", "בעל", "הבית", "שלא", "ברשות", "ובא", "שור", "ממקום", "אחר", "ואכלן", "פטור", "ואם", "הכניס", "ברשות", "חייב", "מאן", "פטור", "ומאן", "חייב", "לאו", "פטור", "בעל", "חצר", "[וחייב", "בעל", "חצר]"]
def context47bp18 : List String := ["איבעיא", "להו", "היכא", "דקביל", "עליה", "נטירותא", "מהו", "דנפשיה", "הוא", "דקביל", "עליה", "או", "דלמא", "אפילו", "נטירותא", "דעלמא", "קביל", "עליה"]
def context48ap1 : List String := ["מאי", "ברשות", "ומאי", "שלא", "ברשות", "איכא"]
def context48ap2 : List String := ["אמרי", "ברשות", "הויא", "לה", "שן", "ברשות", "הניזק", "ושן", "ברשות", "הניזק", "חייבת", "שלא", "ברשות", "הויא", "לה", "שן", "ברה\"ר", "ושן", "ברשות", "הרבים", "פטורה"]
def words : List String := paragraph20 ++ paragraph21

def liability (oxOwner authorized broadUndertaking : Bool) :=
  authorized && (oxOwner || broadUndertaking)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yehudah-b-rebbi-simon» then decide ((context47bp19.drop 1).take 5 = ["דתני", "רב", "יהודה", "בר", "סימון"]) else
  if p = «karna» then decide ((context47bp19.drop 7).take 2 = ["דבי", "קרנא"]) else
  false

theorem subject (permission broad : Bool) :
    (inPassage «rebbi-yehudah-b-rebbi-simon» = true ∧
     inPassage «karna» = true ∧
     (context47bp18.drop 13).take 5 = ["אפילו", "נטירותא", "דעלמא", "קביל", "עליה"] ∧
     (words.drop 1).take 7 = ["לא", "פטור", "בעל", "השור", "וחייב", "בעל", "השור"]) ∧
    (liability false permission true = liability true permission broad) := by
  refine ⟨by decide, ?_⟩
  cases permission <;> cases broad <;> decide

theorem location (custody : Bool) :
    (inPassage «rebbi-yehudah-b-rebbi-simon» = true ∧
     inPassage «karna» = true ∧
     (context48ap1.drop 0).take 6 = ["מאי", "ברשות", "ומאי", "שלא", "ברשות", "איכא"] ∧
     (context48ap2.drop 1).take 6 = ["ברשות", "הויא", "לה", "שן", "ברשות", "הניזק"] ∧
     (words.drop 8).take 3 = ["ואי", "בעל", "השור"]) ∧
    (liability true true custody = true ∧ liability true false custody = false) := by
  refine ⟨by decide, ?_⟩
  cases custody <;> decide

end Talmud.TheOwnerInTheFruitsCase
