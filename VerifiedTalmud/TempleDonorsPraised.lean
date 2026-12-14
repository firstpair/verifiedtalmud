import VerifiedTalmud.Catalog
/-! 37a:4–6. The basin had two spigots and he made it have twelve. The Mishnah lists Ben Gamla, Ben Katin, Munbaz, Helene and Nicanor. Ben Gamla is taken to be Yehoshua ben Gamla. -/
namespace Talmud.TempleDonorsPraised
open Catalog

def paragraph4 : List String := ["מתני׳", "בא", "לו", "למזרח", "העזרה", "לצפון", "המזבח", "הסגן", "מימינו", "וראש", "בית", "אב", "משמאלו", "ושם", "שני", "שעירים", "וקלפי", "היתה", "שם", "ובה", "שני", "גורלו'", "של", "אשכרוע", "היו", "ועשאן", "בן", "גמלא", "של", "זהב", "והיו", "מזכירים", "אותו", "לשבח"]
def paragraph5 : List String := ["בן", "קטין", "עשה", "י\"ב", "דד", "לכיור", "שלא", "היה", "לו", "אלא", "שנים", "ואף", "הוא", "עשה", "מוכני", "לכיור", "שלא", "יהיו", "מימיו", "נפסלין", "בלינה"]
def paragraph6 : List String := ["מונבז", "המלך", "היה", "עושה", "כל", "ידות", "הכלים", "של", "יוה\"כ", "של", "זהב", "הילני", "אמו", "עשתה", "נברשת", "של", "זהב", "על", "פתח", "היכל", "ואף", "היא", "עשתה", "טבלא", "של", "זהב", "שפרשת", "סוטה", "כתובה", "עליה", "נקנור", "נעשו", "נסים", "לדלתותיו", "והיו", "מזכירין", "אותן", "לשבח"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mother (p : Person) : Option Person := if p = «munbaz» then some «queen-helena» else none

def inPassage (p : Person) : Bool :=
  if p = «yehoshua-b-gamla» then decide ((words.drop 26).take 2 = ["בן", "גמלא"]) else
  if p = «ben-qatin» then decide ((words.drop 34).take 2 = ["בן", "קטין"]) else
  if p = «munbaz» then decide ((words.drop 55).take 1 = ["מונבז"]) else
  if p = «queen-helena» then decide ((words.drop 66).take 1 = ["הילני"]) else
  if p = «nikanor» then decide ((words.drop 85).take 1 = ["נקנור"]) else
  false

theorem textualCase (b t : Nat) :
    (inPassage «yehoshua-b-gamla» = true ∧
     inPassage «ben-qatin» = true ∧
     inPassage «munbaz» = true ∧
     inPassage «queen-helena» = true ∧
     inPassage «nikanor» = true ∧
     (words.drop 38).take 7 = ["דד", "לכיור", "שלא", "היה", "לו", "אלא", "שנים"]) ∧
    (b = 2 → t = 12 → t = b + 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «yehoshua-b-gamla» = true ∧
     inPassage «ben-qatin» = true ∧
     inPassage «munbaz» = true ∧
     inPassage «queen-helena» = true ∧
     inPassage «nikanor» = true ∧
     (words.drop 66).take 6 = ["הילני", "אמו", "עשתה", "נברשת", "של", "זהב"]) ∧
    (mother «munbaz» = some «queen-helena») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleDonorsPraised
