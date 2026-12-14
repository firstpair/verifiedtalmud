import VerifiedTalmud.Catalog
/-! 127a:12–14. The first flag marks a creature found on land and the second the weasel. The baraita says every land creature has a sea counterpart except the weasel; Rabbi Zeira finds the verse for it. The first flag marks an inhabited place and the second that it is in Naresh. He says the ponds of Naresh are not part of the settled world; Rav Pappa adds his own curse on Naresh. -/
namespace Talmud.EverythingOnLandIsInTheSea
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "כל", "שיש", "ביבשה", "יש", "בים", "חוץ", "מן", "החולדה", "אמר", "ר'", "זירא", "מאי", "קראה", "(תהלים", "מט,", "ב)", "האזינו", "כל", "יושבי", "חלד"]
def paragraph13 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "ביברי", "דנרש", "אינן", "מן", "הישוב"]
def paragraph14 : List String := ["אמר", "רב", "פפא", "בשמתא", "נרש", "תרביה", "משכיה", "ואליתיה", "(ירמיהו", "כב,", "כט)", "ארץ", "ארץ", "ארץ", "שמעי", "דבר", "ה'", "אמר", "רב", "פפא", "לא", "אבה", "נרש", "שמוע", "דבר", "ה'"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev inSea (onLand weasel : Bool) := onLand && !weasel
abbrev settledPlace (inhabited naresh : Bool) := inhabited && !naresh

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 12).take 1 = ["זירא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 23).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 8 = ["כל", "שיש", "ביבשה", "יש", "בים", "חוץ", "מן", "החולדה"]) ∧
    (inSea true w = !w ∧ inSea false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 28).take 5 = ["ביברי", "דנרש", "אינן", "מן", "הישוב"]) ∧
    (settledPlace s true = false ∧ settledPlace s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EverythingOnLandIsInTheSea
