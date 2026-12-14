import VerifiedTalmud.Catalog
/-! 57a:17–18. Rabbi Elazar son of Rabbi Yehuda of Kefar Bartota excludes two in Rabbi Yehoshua’s name; Rabbi Akiva heard three more from him. The flags mark learning “under” from sacrifices and a tereifa. A tereifa cannot pass under the rod and is excluded regardless; a hybrid is excluded only through the comparison with sacrifices. -/
namespace Talmud.AnimalsExcludedFromTithePen
open Catalog

def paragraph17 : List String := ["ת\"ר", "הכל", "נכנסין", "לדיר", "להתעשר", "חוץ", "מן", "הכלאים", "והטרפה", "דברי", "ר\"א", "בר'", "יהודה", "איש", "כפר", "ברתותא", "שאמר", "משום", "ר'", "יהושע", "אמר", "ר\"ע", "אני", "שמעתי", "הימנו", "אף", "יוצא", "דופן", "ומחוסר", "זמן", "ויתום"]
def paragraph18 : List String := ["ות\"ק", "אי", "גמר", "תחת", "תחת", "מקדשים", "הני", "נמי", "לא", "ואי", "לא", "גמר", "בשלמא", "טרפה", "(ויקרא", "כז,", "לב)", "כל", "אשר", "יעבור", "תחת", "השבט", "כתיב", "פרט", "לטרפה", "שאינה", "עוברת", "אלא", "כלאים", "מנא", "ליה"]

def words : List String := paragraph17 ++ paragraph18
abbrev excludedKinds (diverse tereifa : Nat) : Nat := diverse + tereifa
abbrev excludedFromPen (learnsFromSacrifices isTereifa : Bool) := learnsFromSacrifices || isTereifa

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yehudah-of-bartota» then decide ((words.drop 11).take 5 = ["בר'", "יהודה", "איש", "כפר", "ברתותא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 3 = ["משום", "ר'", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 20).take 4 = ["אמר", "ר\"ע", "אני", "שמעתי"]) else
  false

theorem textualCase (d t c m o : Nat) :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["הכל", "נכנסין", "לדיר", "להתעשר", "חוץ", "מן", "הכלאים", "והטרפה"] ∧
     (words.drop 25).take 6 = ["אף", "יוצא", "דופן", "ומחוסר", "זמן", "ויתום"]) ∧
    (d = 1 → t = 1 → c = 1 → m = 1 → o = 1 → excludedKinds d t + (c + m + o) = 5) := by
  refine ⟨by decide, ?_⟩
  unfold excludedKinds
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 54).take 8 = ["פרט", "לטרפה", "שאינה", "עוברת", "אלא", "כלאים", "מנא", "ליה"]) ∧
    (excludedFromPen l true = true ∧ (excludedFromPen l false = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AnimalsExcludedFromTithePen
