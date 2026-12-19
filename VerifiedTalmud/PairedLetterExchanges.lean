import VerifiedTalmud.Catalog
/-! 103b:13–14. Transcribe eight pairs followed by mem and samekh. Normalize letter names to medial characters. Compare the two directions explicitly, keeping final forms and open or closed forms as additional warnings. Group the listed section changes, prose and song reversals, use of material other than ink, and gold for divine names. None cancels another under the stated storage rule. -/
namespace Talmud.PairedLetterExchanges
open Catalog

def paragraph13 : List String := ["מיתיבי", "(דברים", "ו,", "ט)", "וכתבתם", "שתהא", "כתיבה", "תמה", "שלא", "יכתוב", "אלפין", "עיינין", "עיינין", "אלפין", "ביתין", "כפין", "כפין", "ביתין", "גמין", "צדין", "צדין", "גמין", "דלתין", "רישין", "רישין", "דלתין", "היהין", "חיתין", "חיתין", "היהין", "ווין", "יודין", "יודין", "ווין", "זיינין", "נונין", "נונין", "זיינין", "טיתין", "פיפין", "פיפין", "טיתין"]
def paragraph14 : List String := ["כפופין", "פשוטין", "פשוטין", "כפופין", "מימין", "סמכין", "סמכין", "מימין", "סתומין", "פתוחין", "פתוחין", "סתומין", "פרשה", "פתוחה", "לא", "יעשנה", "סתומה", "סתומה", "לא", "יעשנה", "פתוחה", "כתבה", "כשירה", "או", "שכתב", "את", "השירה", "כיוצא", "בה", "או", "שכתב", "שלא", "בדיו", "או", "שכתב", "את", "האזכרות", "בזהב", "הרי", "אלו", "יגנזו"]

def words : List String := paragraph13 ++ paragraph14
def pairs : List (Char × Char) :=
  "אבגדהוזטמ".toList.zip "עכצרחינפס".toList
def swaps := pairs ++ pairs.map Prod.swap
def deposit (changedSection changedVerse nonInk gold : Bool) :=
  changedSection || changedVerse || nonInk || gold

theorem textualCase  :
    ((words.drop 5).take 3 = ["שתהא", "כתיבה", "תמה"] ∧
     (words.drop 10).take 4 = ["אלפין", "עיינין", "עיינין", "אלפין"] ∧
     (words.drop 30).take 4 = ["ווין", "יודין", "יודין", "ווין"] ∧
     (words.drop 38).take 4 = ["טיתין", "פיפין", "פיפין", "טיתין"] ∧
     (words.drop 42).take 8 = ["כפופין", "פשוטין", "פשוטין", "כפופין", "מימין", "סמכין", "סמכין", "מימין"]) ∧
    (swaps.length = 18 ∧ swaps.Nodup ∧ (∀ p ∈ swaps, p.swap ∈ swaps)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  intro p h
  unfold swaps at *
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,h,rfl⟩))
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact List.mem_append.mpr (.inl (by simpa using hq))

theorem consequence (a b c d : Bool) :
    ((words.drop 50).take 4 = ["סתומין", "פתוחין", "פתוחין", "סתומין"] ∧
     (words.drop 54).take 5 = ["פרשה", "פתוחה", "לא", "יעשנה", "סתומה"] ∧
     (words.drop 63).take 8 = ["כתבה", "כשירה", "או", "שכתב", "את", "השירה", "כיוצא", "בה"] ∧
     (words.drop 72).take 3 = ["שכתב", "שלא", "בדיו"] ∧
     (words.drop 78).take 5 = ["האזכרות", "בזהב", "הרי", "אלו", "יגנזו"]) ∧
    (deposit a b c d = false ↔ a = false ∧ b = false ∧ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.PairedLetterExchanges
