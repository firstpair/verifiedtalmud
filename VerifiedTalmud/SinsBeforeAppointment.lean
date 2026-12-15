import VerifiedTalmud.Catalog
/-! 10a:5–6. The first flag marks a sin before the appointment, the second that it became known before the appointment; then they are liable as commoners, and if it became known only afterwards they are exempt. ר"ש in this mishna is taken as Rabbi Shimon bar Yoḥai. The first flag marks a king, the second that only the Lord his God is above him; the nasi is the one who has both. -/
namespace Talmud.SinsBeforeAppointment
open Catalog

def paragraph5 : List String := ["מתני׳", "חטאו", "עד", "שלא", "נתמנו", "ואח\"כ", "נתמנו", "הרי", "אלו", "כהדיוטות", "ר\"ש", "אומר", "אם", "נודע", "להם", "עד", "שלא", "נתמנו", "חייבים", "ומשנתמנו", "פטורים"]
def paragraph6 : List String := ["איזהו", "נשיא", "זה", "מלך", "שנאמר", "(ויקרא", "ד,", "כב)", "מכל", "מצות", "ה'", "אלהיו", "שאין", "על", "גביו", "אלא", "ה'", "אלהיו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev shimonLiable (sinnedBefore knownBefore : Bool) := sinnedBefore && knownBefore
abbrev isNasi (king onlyGodAbove : Bool) := king && onlyGodAbove

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 7 = ["אם", "נודע", "להם", "עד", "שלא", "נתמנו", "חייבים"]) ∧
    (shimonLiable true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 4 = ["שאין", "על", "גביו", "אלא"]) ∧
    (isNasi k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SinsBeforeAppointment
