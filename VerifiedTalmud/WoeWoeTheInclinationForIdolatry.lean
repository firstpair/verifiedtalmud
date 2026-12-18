import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64a:3. The flags mark the reward for overcoming the inclination and its still doing harm. It still dances among us, so though it was given only for reward, we want neither it nor its reward. Rav Yehuda says this, and some say Rabbi Yonatan (the Amora); both are named as alternative attributions. The numbers count each harm: it destroyed the Temple, burned the Sanctuary, killed the righteous and exiled Israel, four in all. -/
namespace Talmud.WoeWoeTheInclinationForIdolatry
open Catalog

def words : List String := ["ת\"ש", "(נחמיה", "ט,", "ד)", "ויזעקו", "בקול", "גדול", "אל", "ה'", "אלהיהם", "מאי", "אמור", "אמר", "רב", "יהודה", "ואיתימא", "ר'", "יונתן", "בייא", "בייא", "היינו", "דאחרביה", "לביתא", "וקליא", "להיכלא", "וקטלינהו", "לצדיקי", "ואגלינהו", "לישראל", "מארעייהו", "ועדיין", "הוא", "מרקד", "בינן", "כלום", "יהבתיה", "לן", "אלא", "לקבולי", "ביה", "אגרא", "לא", "איהו", "בעינן", "ולא", "אגריה", "בעינן", "בתר", "דאביקו", "ביה"]

abbrev keepInclination (rewardForResisting stillHarms : Bool) := rewardForResisting && !stillHarms
abbrev harmsDone (temple sanctuary righteous exile : Nat) : Nat := temple + sanctuary + righteous + exile

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 16).take 2 = ["ר'", "יונתן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «nehemiah» then decide ((words.drop 1).take 1 = ["(נחמיה"]) else
  false

theorem textualCase (r h : Bool) :
    (participant «nehemiah» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 41).take 6 = ["לא", "איהו", "בעינן", "ולא", "אגריה", "בעינן"]) ∧
    (keepInclination r true = false ∧ keepInclination true false = true ∧ keepInclination false h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

theorem consequence (a b c d : Nat) :
    (participant «nehemiah» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 20).take 9 = ["היינו", "דאחרביה", "לביתא", "וקליא", "להיכלא", "וקטלינהו", "לצדיקי", "ואגלינהו", "לישראל"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → harmsDone a b c d = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold harmsDone
  omega

end Talmud.WoeWoeTheInclinationForIdolatry
